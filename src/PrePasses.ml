(** This files contains passes we apply on the AST *before* calling the
    (concrete/symbolic) interpreter on it *)

open Types
open TypesUtils
open Expressions
open ExpressionsUtils
open LlbcAst
open Utils
open LlbcAstUtils
open Errors

let log = Logging.pre_passes_log

let statement_to_string (crate : crate) =
  let fmt_env = Print.crate_to_fmt_env crate in
  Print.statement_to_string fmt_env "" "  "

let call_to_string (crate : crate) =
  let fmt_env = Print.crate_to_fmt_env crate in
  Print.call_to_string fmt_env "  "

let fun_decl_ref_to_string (crate : crate) =
  let fmt_env = Print.crate_to_fmt_env crate in
  Print.fun_decl_ref_to_string fmt_env

let generic_args_to_string (crate : crate) (generics : generic_args) =
  let fmt_env = Print.crate_to_fmt_env crate in
  let generics, traits = Print.generic_args_to_strings fmt_env generics in
  "<" ^ String.concat ", " (generics @ traits) ^ ">"

let generic_params_to_string (crate : crate) (generics : generic_params) =
  let fmt_env = Print.crate_to_fmt_env crate in
  let generics, traits = Print.generic_params_to_strings fmt_env generics in
  "<" ^ String.concat ", " (generics @ traits) ^ ">"

(** Erase the useless body regions.

    We erase the body regions which appear in:
    - locals
    - places

    We only keep those used in function calls. *)
let erase_body_regions (crate : crate) (f : fun_decl) : fun_decl =
  let f0 = f in

  let erase_visitor =
    object
      inherit [_] map_statement

      method! visit_fn_operand _ x =
        (* Do not erase the use of body regions inside function operands *)
        x

      method! visit_RBody _ _ = RErased
      method! visit_RVar _ _ = RErased
    end
  in

  (* Map  *)
  let body =
    match f.body with
    | StructuredBody body ->
        let body =
          {
            body with
            locals =
              {
                body.locals with
                locals =
                  List.map Contexts.local_erase_regions body.locals.locals;
              };
          }
        in
        StructuredBody
          { body with body = erase_visitor#visit_block 0 body.body }
    | other -> other
  in

  let f : fun_decl = { f with body } in
  [%ldebug
    let env = Print.crate_to_fmt_env crate in
    "Before/after [erase_body_regions]:\n"
    ^ Print.fun_decl_to_string env "" "  " f0
    ^ "\n\n"
    ^ Print.fun_decl_to_string env "" "  " f];
  f

(** Replace the occurrences of [core::intrinsics::unreachable] with
    [UndefinedBehavior]. This helps with the analyzes and the symbolic
    evaluation (in particular, we stop the evaluation when encountering an
    [UndefinedBehavior] - this can help us avoid merging control-flow after a
    match for instance *)
let remove_unreachable (crate : crate) (f : fun_decl) : fun_decl =
  let impl_pat = NameMatcher.parse_pattern "core::intrinsics::unreachable" in
  let match_name = ExtractName.match_name crate in

  let is_unreachable (st : statement) : bool =
    match st.kind with
    | Call (call, _, _) -> (
        match call.func with
        | FnOpRegular { kind; _ } -> (
            match kind with
            | Fun fid ->
                let fun_decl =
                  [%silent_unwrap_opt_span] (Some st.span)
                    (FunDeclId.Map.find_opt fid crate.fun_decls)
                in
                match_name impl_pat fun_decl.item_meta.name
            | _ -> false)
        | FnOpDynamic _ -> false)
    | _ -> false
  in
  let rec update (stl : statement list) : statement list =
    match stl with
    | [] -> []
    | st :: stl ->
        if is_unreachable st then [ { st with kind = UndefinedBehavior } ]
        else st :: update stl
  in
  let visitor =
    object
      inherit [_] map_statement_base as super

      method! visit_block env b =
        let b = { b with statements = update b.statements } in
        super#visit_block env b
    end
  in
  match f.body with
  | StructuredBody body ->
      let body = { body with body = visitor#visit_block () body.body } in
      { f with body = StructuredBody body }
  | _ -> f

(** The Rust compiler generates a unique implementation of [Default] for arrays
    for every choice of length. For instance, if we write:
    {[
      let a: [u8; 32] = default ();
      let b: [u8; 64] = default ();
      ...
    ]}
    then rustc will introduce two different implementations of [Default]: an
    implementation for [u8; 32] and a different one for [u8; 64].

    For the purpose of the translation, we prefer using a single implementation
    which is generic in the length of the array. This pass thus replaces all the
    implementations of [Default<[T; N]>] with a single implementation.

    Concretely, we spot all the instances of [Default<[T; N]>] where [N] is a
    concrete array. We update the first such implementation so that it becomes
    generic in the length of the array, and replace all the other ones with this
    implementation. We also remove the useless implementations. *)
let update_array_default (crate : crate) : crate =
  let pctx = Print.crate_to_fmt_env crate in
  let impl_pat = NameMatcher.parse_pattern "core::default::Default" in
  let match_name = ExtractName.match_name crate in

  (* Helper: check whether a trait impl matches the [Default<[T; N]>] pattern,
     and if so return its array length [N]. We ignore the case where the length
     is equal to 0, because in this case rustc uses a different impl which
     doesn't require that the type of the elements also has a default
     implementation. *)
  let matches_default_array (impl : trait_impl) : constant_expr option =
    let trait_decl =
      [%silent_unwrap_opt_span] (Some impl.item_meta.span)
        (TraitDeclId.Map.find_opt impl.impl_trait.id crate.trait_decls)
    in
    if not (match_name impl_pat trait_decl.item_meta.name) then None
    else
      match impl.impl_trait.generics with
      | {
       regions = [];
       types =
         [
           TArray
             ( TVar (Free _),
               ({ kind = CInteger (UnsignedInteger (Usize, nv)); _ } as n),
               _ );
         ];
       const_generics = [];
       trait_refs = _;
      }
        when Z.to_int nv != 0 -> Some n
      | _ -> None
  in

  (* First pass: collect all the trait impls matching [Default<[T; N]>] and
     their default methods, together with the array length [N]. *)
  let impls = ref TraitImplId.TreeMap.empty in
  let methods = ref FunDeclId.TreeMap.empty in
  TraitImplId.Map.iter
    (fun _ (impl : trait_impl) ->
      match matches_default_array impl with
      | None -> ()
      | Some n ->
          [%ldebug
            "found a matching impl.\n - decl_generics: "
            ^ Print.generic_args_to_string pctx impl.impl_trait.generics];
          impls := TraitImplId.TreeMap.add impl.def_id n !impls;
          [%sanity_check_opt_span] None
            (TraitMethodId.Map.cardinal impl.methods = 1);
          let meth = List.hd (TraitMethodId.Map.values impl.methods) in
          [%sanity_check_opt_span] None
            (meth.binder_params = empty_generic_params);
          let method_id = meth.binder_value.id in
          methods := FunDeclId.TreeMap.add method_id n !methods)
    crate.trait_impls;
  let impls = !impls in
  let methods = !methods in

  (* If we didn't find any matching impl, there is nothing to do. *)
  if TraitImplId.TreeMap.is_empty impls then crate
  else
    (* Pick the impl into which we will merge all the others.  Prefer the smallest id
       among the impls whose def_id appears in the declarations to extract, so that the
       merged impl is actually emitted. If none of the matching impls is in the
       declarations, fall back to the smallest id: the merging is still useful so that
       builtin name mappings (which match the generic pattern [@T; @N]) can resolve
       references at use sites. *)
    let decl_ids = ref TraitImplId.TreeSet.empty in
    let collect_visitor =
      object
        inherit [_] iter_crate

        method! visit_trait_impl_id _ id =
          TraitImplId.TreeSet.add_in_place id decl_ids
      end
    in
    List.iter
      (collect_visitor#visit_declaration_group ())
      (Option.get crate.declarations);
    let impls_in_decls =
      TraitImplId.TreeMap.filter
        (fun id _ -> TraitImplId.TreeSet.mem id !decl_ids)
        impls
    in
    let merged_impl_id, _ =
      if TraitImplId.TreeMap.is_empty impls_in_decls then
        TraitImplId.TreeMap.min_binding impls
      else TraitImplId.TreeMap.min_binding impls_in_decls
    in
    let merged_impl =
      [%silent_unwrap_opt_span] None
        (TraitImplId.Map.find_opt merged_impl_id crate.trait_impls)
    in
    let merged_method =
      let meth = List.hd (TraitMethodId.Map.values merged_impl.methods) in
      meth.binder_value.id
    in

    (* Update the chosen merged_impl in place: make it generic in the
       array length. *)
    let merged_impl =
      let cg_id = ConstGenericVarId.zero in
      let cg : Types.constant_expr =
        { kind = CVar (Free cg_id); ty = TypesUtils.mk_usize_ty }
      in
      let elem_ty =
        match merged_impl.impl_trait.generics.types with
        | [ TArray ((TVar (Free _) as elem_ty), _, _) ] -> elem_ty
        | _ -> [%internal_error] merged_impl.item_meta.span
      in
      let generics =
        {
          merged_impl.impl_trait.generics with
          types = [ TArray (elem_ty, cg, None) ];
        }
      in
      let impl_trait = { merged_impl.impl_trait with generics } in
      let params =
        {
          merged_impl.generics with
          const_generics =
            [ { index = cg_id; name = "N"; ty = TypesUtils.mk_usize_ty } ];
        }
      in
      { merged_impl with impl_trait; generics = params }
    in

    (* Replace [merged_impl] in [crate.trait_impls] and filter out the
       other matching impls. *)
    let crate =
      {
        crate with
        trait_impls =
          TraitImplId.Map.filter_map
            (fun id impl ->
              if id = merged_impl.def_id then Some merged_impl
              else if TraitImplId.TreeMap.mem id impls then None
              else Some impl)
            crate.trait_impls;
      }
    in

    (* Filter the functions *)
    let visit_fun id (fdecl : fun_decl) =
      match FunDeclId.TreeMap.find_opt id methods with
      | None -> Some fdecl
      | Some _ ->
          if id = merged_method then (
            (* Update the method *)
            let cg_id = ConstGenericVarId.zero in
            let cg : Types.constant_expr =
              { kind = CVar (Free cg_id); ty = TypesUtils.mk_usize_ty }
            in
            let sg = fdecl.signature in
            [%sanity_check_opt_span] None (sg.inputs = []);
            match sg.output with
            | TArray ((TVar (Free _) as elem_ty), _, _) ->
                let generics =
                  {
                    fdecl.generics with
                    const_generics =
                      [
                        {
                          index = cg_id;
                          name = "N";
                          ty = TypesUtils.mk_usize_ty;
                        };
                      ];
                  }
                in
                let sg = { sg with output = TArray (elem_ty, cg, None) } in
                let fdecl = { fdecl with signature = sg; generics } in
                Some fdecl
            | _ -> [%internal_error] fdecl.item_meta.span)
          else (* Filter *)
            None
    in
    let filter_ids_visitor =
      object
        inherit [_] filter_decl_id

        method! visit_trait_impl_id _ id =
          match TraitImplId.TreeMap.find_opt id impls with
          | None -> Some id
          | Some _ -> if id = merged_impl.def_id then Some id else None

        method! visit_fun_decl_id _ id =
          match FunDeclId.TreeMap.find_opt id methods with
          | None -> Some id
          | Some _ -> if id = merged_method then Some id else None
      end
    in
    let crate =
      {
        crate with
        fun_decls = FunDeclId.Map.filter_map visit_fun crate.fun_decls;
        declarations =
          Some
            (filter_ids_visitor#visit_declaration_groups ()
               (Option.get crate.declarations));
      }
    in

    (* Update all the definitions in the crate *)
    let visitor =
      object
        inherit [_] map_crate_with_span as super

        method! visit_TraitImpl env impl_ref =
          match TraitImplId.TreeMap.find_opt impl_ref.id impls with
          | None -> super#visit_TraitImpl env impl_ref
          | Some n ->
              super#visit_TraitImpl env
                {
                  id = merged_impl.def_id;
                  generics = { impl_ref.generics with const_generics = [ n ] };
                }

        method! visit_fn_ptr env fn_ptr =
          match fn_ptr.kind with
          | Fun fid -> begin
              match FunDeclId.TreeMap.find_opt fid methods with
              | None -> super#visit_fn_ptr env fn_ptr
              | Some n ->
                  let fn_ptr =
                    {
                      kind = Fun merged_method;
                      generics = { fn_ptr.generics with const_generics = [ n ] };
                    }
                  in
                  super#visit_fn_ptr env fn_ptr
            end
          | _ -> super#visit_fn_ptr env fn_ptr
      end
    in
    visitor#visit_crate None crate

exception FoundStatement of statement

(** Check that loops:
    - do not contain early returns
    - do not continue/break to outer loops

    We also attempt to update the loops so that they have the proper shape (for
    instance, if a loop has returns but no breaks, we replace the returns with
    breaks, and move the returns after the loop).

    We do the following transformations:

    # Transformation 1:
    {[
      loop {
        if e {
          return;
        } else {
          continue;
        }
      }

        ~~>

      loop {
        if e {
          break;
        } else {
          continue;
        }
      };
      return;
    ]}

    # Transformation 2:
    {[
      loop {
        if e0 {
          st0;
          return;
        } else if e1 {
          st1;
          break;
        } else {
          continue;
        }
      }
      st2;
      return;

        ~~>

      loop {
        if e0 {
          st0;
          break;
        } else if e1 {
          st1;
          st2;
          break;
        } else {
          continue;
        }
      }
      return;
    ]}

    # Transformation 3:
    {[
      loop {
        if e0 {
          st0;
          return;
        } else if e1 {
          st1;
          break;
        } else {
          continue;
        }
      }
      st2;
      panic;

        ~~>

      loop {
        if e0 {
          st0;
          break;
        } else if e1 {
          st1;
          st2;
          panic;
        } else {
          continue;
        }
      }
      return;
    ]} *)
(** Does [update_loops] need the returns in the loops of this body replaced by
    a flag first? It does when a return sits in a nested loop, or in a loop that
    also breaks and is not followed, in its block, by a return or a panic: the
    two shapes the transformations of [update_loops] cannot handle. *)
let loop_returns_need_flag (body : block) : bool =
  let rec block_has_return (depth : int) (b : block) : bool =
    List.exists (stmt_has_return depth) b.statements
  and stmt_has_return depth st =
    match st.kind with
    | Return -> depth >= 1
    | Loop l -> block_has_return (depth + 1) l
    | Switch (_, bl) -> List.exists (block_has_return depth) bl
    | _ -> false
  in
  let rec deep_return (depth : int) (b : block) : bool =
    List.exists
      (fun st ->
        match st.kind with
        | Return -> depth >= 2
        | Loop l -> deep_return (depth + 1) l
        | Switch (_, bl) -> List.exists (deep_return depth) bl
        | _ -> false)
      b.statements
  in
  let rec has_break (b : block) : bool =
    List.exists
      (fun st ->
        match st.kind with
        | Break _ -> true
        | Loop l -> has_break l
        | Switch (_, bl) -> List.exists has_break bl
        | _ -> false)
      b.statements
  in
  let rec ends_in_exit (after : statement list) : bool =
    match after with
    | [] -> false
    | st :: after -> (
        match st.kind with
        | Return | Panic _ | UnwindTerminate _ | UndefinedBehavior -> true
        | _ -> ends_in_exit after)
  in
  let rec stmt_has_loop (st : statement) : bool =
    match st.kind with
    | Loop _ -> true
    | Switch (_, bl) -> List.exists (fun (b : block) -> List.exists stmt_has_loop b.statements) bl
    | _ -> false
  in
  (* Loops at depth 0 (outside any loop) whose body returns and breaks *)
  let rec bad_loop (b : block) : bool =
    let rec go (stl : statement list) =
      match stl with
      | [] -> false
      | st :: after -> (
          match st.kind with
          | Loop l ->
              (block_has_return 1 l && has_break l && not (ends_in_exit after))
              (* [update_loops] would move the rest of the block, with its
                 loop, into this loop: the joins of the nested loop then lose
                 track of the borrows the inner loop gives back (for instance
                 the mutable iterator of a [for] loop) *)
              || (block_has_return 1 l && List.exists stmt_has_loop after)
              || go after
          | Switch (_, bl) -> List.exists bad_loop bl || go after
          | _ -> go after)
    in
    go b.statements
  in
  deep_return 0 body || bad_loop body

(** Replace the returns inside loops with a flag (witness fork).

    {[
      let mut ret = false;
      ...
      loop {                       loop {
        ...                          ...
        loop {                       loop {
          ... return; ...    ~~>       ... ret = true; break; ...
        }                            }
        ...                          if ret { break; }
      }                              ...
                                   }
                                   if ret { return; }
    ]}

    The value returned is already in the return place when [return] is reached,
    and nothing runs between the inner [break] and the outer [return]: after
    every loop the flag is checked first. Only [break 0] is introduced. *)
let flag_loop_returns (_crate : crate) (f : fun_decl) : fun_decl =
  match f.body with
  | StructuredBody body ->
      let span = f.item_meta.span in
      let flag_id = LocalId.of_int (List.length body.locals.locals) in
      let bool_ty = TScalar TBool in
      let flag_local =
        {
          index = flag_id;
          local_ty = bool_ty;
          name = Some "ret_flag";
          span;
          is_mutable = true;
          borrowck_constraints = [];
          drop_flag_for = None;
        }
      in
      let flag_place = { kind = PlaceLocal flag_id; ty = bool_ty } in
      let mk_st span kind : statement =
        { span; statement_id = StatementId.zero; kind; comments_before = [] }
      in
      let mk_block span statements : block =
        { span; block_id = BlockId.zero; statements }
      in
      let set_flag span (b : bool) =
        mk_st span
          (Assign
             ( flag_place,
               Use (Constant { kind = CBool b; ty = bool_ty }, NoRetag) ))
      in
      let if_flag span (k : statement_kind) =
        let data =
          {
            scrutinee = SwitchValue (Read flag_place);
            branches =
              [
                ({ kind = CBool true; ty = bool_ty }, BranchId.of_int 0);
                ({ kind = CBool false; ty = bool_ty }, BranchId.of_int 1);
              ];
            fallback = None;
          }
        in
        mk_st span
          (Switch (data, [ mk_block span [ mk_st span k ]; mk_block span [] ]))
      in
      let rec tr_block (depth : int) (b : block) : block =
        { b with statements = List.concat_map (tr_stmt depth) b.statements }
      and tr_stmt depth st =
        match st.kind with
        | Return when depth >= 1 ->
            [ set_flag st.span true; { st with kind = Break 0 } ]
        | Loop l ->
            let l = tr_block (depth + 1) l in
            let exit = if depth >= 1 then Break 0 else Return in
            [ { st with kind = Loop l }; if_flag st.span exit ]
        | Switch (d, bl) ->
            [ { st with kind = Switch (d, List.map (tr_block depth) bl) } ]
        | _ -> [ st ]
      in
      let b = tr_block 0 body.body in
      let b = { b with statements = set_flag span false :: b.statements } in
      let locals =
        { body.locals with locals = body.locals.locals @ [ flag_local ] }
      in
      { f with body = StructuredBody { body with body = b; locals } }
  | _ -> f

(** Move out of a loop the branches that leave the function after running a
    loop of their own (witness fork).

    {[
      loop {                         loop {
        if c {                         if c {
          ...                            ...
          continue;                      continue;
        } else {                       } else {
          st;           ~~>              exit = true;
          for x in it { .. }             break;
          return;                      }
        }                            }
      }                              if exit {
                                       st;
                                       for x in it { .. }
                                       return;
                                     }
    ]}

    Charon puts the code that follows a [while] loop with an early [return] in
    the branch of the loop that exits it, and the symbolic execution then sees
    the loop of that code as nested in the outer loop: the joins of the outer
    loop lose track of what the inner loop gives back (for instance the mutable
    iterator of a [for] loop), and the translation is wrong or fails. The branch
    ends with [return] and does not break out of or continue the outer loop, so
    running it just after the outer loop, which nothing else can reach then, is
    the same. *)
let hoist_loop_exits (f : fun_decl) : fun_decl =
  match f.body with
  | StructuredBody body ->
      let bool_ty = TScalar TBool in
      let locals = ref body.locals.locals in
      let mk_st span kind : statement =
        { span; statement_id = StatementId.zero; kind; comments_before = [] }
      in
      let mk_block span statements : block =
        { span; block_id = BlockId.zero; statements }
      in
      let new_flag span =
        let index = LocalId.of_int (List.length !locals) in
        locals :=
          !locals
          @ [
              {
                index;
                local_ty = bool_ty;
                name = Some "exit_flag";
                span;
                is_mutable = true;
                borrowck_constraints = [];
                drop_flag_for = None;
              };
            ];
        { kind = PlaceLocal index; ty = bool_ty }
      in
      let set_flag span pl (b : bool) =
        mk_st span
          (Assign (pl, Use (Constant { kind = CBool b; ty = bool_ty }, NoRetag)))
      in
      let if_flag span pl (b : block) =
        let data =
          {
            scrutinee = SwitchValue (Read pl);
            branches =
              [
                ({ kind = CBool true; ty = bool_ty }, BranchId.of_int 0);
                ({ kind = CBool false; ty = bool_ty }, BranchId.of_int 1);
              ];
            fallback = None;
          }
        in
        mk_st span (Switch (data, [ b; mk_block span [] ]))
      in
      let rec has_loop (b : block) =
        List.exists
          (fun (st : statement) ->
            match st.kind with
            | Loop _ -> true
            | Switch (_, bl) -> List.exists has_loop bl
            | _ -> false)
          b.statements
      in
      (* A [continue] that leaves [b], or a [break] that leaves the loop [b]
         is in, under [depth] loops of [b] *)
      let rec escapes depth (b : block) =
        List.exists
          (fun (st : statement) ->
            match st.kind with
            | Continue n -> n >= depth
            | Break n -> n > depth
            | Loop l -> escapes (depth + 1) l
            | Switch (_, bl) -> List.exists (escapes depth) bl
            | _ -> false)
          b.statements
      in
      (* The [break]s out of the loop [b] is in run [after] *)
      let rec inline_breaks after depth (b : block) : block =
        {
          b with
          statements =
            List.concat_map
              (fun (st : statement) ->
                match st.kind with
                | Break n when n = depth -> after
                | Loop l -> [ { st with kind = Loop (inline_breaks after (depth + 1) l) } ]
                | Switch (d, bl) ->
                    [ { st with kind = Switch (d, List.map (inline_breaks after depth) bl) } ]
                | _ -> [ st ])
              b.statements;
        }
      in
      let rec ends_in_exit (stl : statement list) =
        match List.rev stl with
        | { kind = Return | Panic _ | UnwindTerminate _ | UndefinedBehavior; _ } :: _ ->
            true
        | { kind = Switch (_, bl); _ } :: _ ->
            List.for_all (fun (b : block) -> ends_in_exit b.statements) bl
        | _ -> false
      in
      let changed = ref false in
      (* An arm of a switch, in the body of a loop and outside its inner loops,
         that leaves the loop: it ends with [return] (or a panic) or [break 0],
         and does not otherwise continue the loop or break out of it, except to
         the code after it [after] (which we inline) *)
      (* Does every path through [b] leave it: by [return] (or a panic), or by
         [break 0] out of the loop [b] is in? *)
      let rec all_paths_leave (stl : statement list) =
        match List.rev stl with
        | { kind = Return | Panic _ | UnwindTerminate _ | UndefinedBehavior | Break 0; _ } :: _ ->
            true
        | { kind = Switch (_, bl); _ } :: _ ->
            List.for_all (fun (b : block) -> all_paths_leave b.statements) bl
        | _ -> false
      in
      let is_exit_arm after (b : block) =
        after <> None && all_paths_leave b.statements && not (escapes 0 b)
      in
      (* Collect the exit arms (by physical identity) *)
      let rec exit_arms after (b : block) : block list =
        List.concat_map
          (fun (st : statement) ->
            match st.kind with
            | Switch (_, bl) ->
                List.concat_map
                  (fun arm -> if is_exit_arm after arm then [ arm ] else exit_arms after arm)
                  bl
            | _ -> [])
          b.statements
      in
      let rec replace_arms (arms : (block * place) list) (b : block) : block =
        {
          b with
          statements =
            List.map
              (fun (st : statement) ->
                match st.kind with
                | Switch (d, bl) ->
                    let bl =
                      List.map
                        (fun arm ->
                          match List.assq_opt arm arms with
                          | Some fl ->
                              mk_block arm.span
                                [ set_flag arm.span fl true; mk_st arm.span (Break 0) ]
                          | None -> replace_arms arms arm)
                        bl
                    in
                    { st with kind = Switch (d, bl) }
                | _ -> st)
              b.statements;
        }
      in
      (* Outside any loop; [k]: what runs once the block is done (empty at the
         end of the body, which returns) *)
      let rec tr_block k (b : block) : block =
        { b with statements = tr_stmts k b.statements }
      and tr_stmts k (stl : statement list) : statement list =
        match stl with
        | [] -> []
        | st :: rest -> (
            let rest_k = rest @ k in
            match st.kind with
            | Loop l when ends_in_exit rest_k -> (
                let arms = exit_arms (Some rest_k) l in
                (* What is left of the loop once the exit arms are removed *)
                let rec strip (b : block) : block =
                  {
                    b with
                    statements =
                      List.map
                        (fun (st : statement) ->
                          match st.kind with
                          | Switch (d, bl) ->
                              {
                                st with
                                kind =
                                  Switch
                                    ( d,
                                      List.map
                                        (fun arm ->
                                          if List.memq arm arms then mk_block arm.span []
                                          else strip arm)
                                        bl );
                              }
                          | _ -> st)
                        b.statements;
                  }
                in
                (* Does it leave the loop: [return], or [break] out of it *)
                let rec exits depth (b : block) =
                  List.exists
                    (fun (st : statement) ->
                      match st.kind with
                      | Return -> true
                      | Break n -> n >= depth
                      | Loop l -> exits (depth + 1) l
                      | Switch (_, bl) -> List.exists (exits depth) bl
                      | _ -> false)
                    b.statements
                in
                (* Every exit is an exit arm, and one of them runs a loop *)
                if arms = [] || not (List.exists has_loop arms) || exits 0 (strip l)
                then st :: tr_stmts k rest
                else
                  let flags = List.map (fun (a : block) -> (a, new_flag a.span)) arms in
                  let l = replace_arms flags l in
                  changed := true;
                  (* The arm, where leaving the loop runs what follows it *)
                  let body_of (a : block) = tr_block rest_k (inline_breaks rest_k 0 a) in
                  let rec chain = function
                    | [] -> []
                    | [ ((a : block), _) ] -> (body_of a).statements
                    | (a, fl) :: others ->
                        [ if_flag st.span fl (body_of a) |> fun s ->
                          match s.kind with
                          | Switch (d, [ t; _ ]) ->
                              { s with kind = Switch (d, [ t; mk_block st.span (chain others) ]) }
                          | _ -> s ]
                  in
                  List.map (fun (_, fl) -> set_flag st.span fl false) flags
                  @ [ { st with kind = Loop l } ]
                  @ chain flags)
            | Switch (d, bl) ->
                { st with kind = Switch (d, List.map (tr_block rest_k) bl) } :: tr_stmts k rest
            | Loop _ -> st :: tr_stmts k rest
            | _ -> st :: tr_stmts k rest)
      in
      let b = tr_block [] body.body in
      if not !changed then f
      else
        let locals = { body.locals with locals = !locals } in
        { f with body = StructuredBody { body with body = b; locals } }
  | _ -> f

(** Read, right after a loop, the local a mutable iterator of the loop borrows
    (witness fork).

    {[
      it = IntoIterator::into_iter(VecDeque::iter_mut(&mut v));
      loop { .. it.next() .. }
      _r = &v;    // added
      ...
    ]}

    The iterator is dead once the loop is left, so reading [v] there changes
    nothing. It makes the symbolic execution end the borrow of the iterator
    at once, while it knows the iterator's final value. Otherwise the borrow
    may be ended only after a join of the contexts that follow the loop (an
    [if]), which loses that value: the loop then gives back a function of the
    iterator instead of the iterator, and the translation is ill-typed.

    Only when the values that hold the borrow (the local the borrow is put in,
    and those computed from it before the loop) are not used after it. *)
let end_loop_iterator_borrows (_crate : crate) (f : fun_decl) : fun_decl =
  match f.body with
  | StructuredBody body ->
      let locals = ref body.locals.locals in
      let changed = ref false in
      let mk_st span kind : statement =
        { span; statement_id = StatementId.zero; kind; comments_before = [] }
      in
      let fresh span ty =
        let index = LocalId.of_int (List.length !locals) in
        locals :=
          !locals
          @ [
              {
                index;
                local_ty = ty;
                name = None;
                span;
                is_mutable = false;
                borrowck_constraints = [];
                drop_flag_for = None;
              };
            ];
        index
      in
      (* Locals a statement mentions, its sub-blocks excluded *)
      let mentioned (st : statement) : LocalId.Set.t =
        let acc = ref LocalId.Set.empty in
        let v =
          object
            inherit [_] iter_statement
            method! visit_PlaceLocal _ id = acc := LocalId.Set.add id !acc
            method! visit_block _ _ = ()
          end
        in
        (match st.kind with
        | StorageLive _ | StorageDead _ -> ()
        | _ -> v#visit_statement () st);
        !acc
      in
      (* Locals mentioned in a list of statements and their loops and
         branches; not in the blocks run on unwinding (which drop locals) *)
      let rec mentioned_deep (stl : statement list) : LocalId.Set.t =
        List.fold_left
          (fun acc (st : statement) ->
            match st.kind with
            | Loop l -> LocalId.Set.union acc (mentioned_deep l.statements)
            | Switch (_, bl) ->
                List.fold_left
                  (fun acc (b : block) -> LocalId.Set.union acc (mentioned_deep b.statements))
                  (LocalId.Set.union acc (mentioned st))
                  bl
            | _ -> LocalId.Set.union acc (mentioned st))
          LocalId.Set.empty stl
      in
      let defined (st : statement) : local_id option =
        match st.kind with
        | Assign ({ kind = PlaceLocal y; _ }, _) | Call (_, { kind = PlaceLocal y; _ }, _) ->
            Some y
        | _ -> None
      in
      (* [before]: the statements before the loop in its block, closest first *)
      let borrowed_local (before : statement list) (loop_body : block)
          (after : statement list) : (local_id * ty) option =
        let rec find seen = function
          | [] -> None
          | ({ kind = Loop _; _ } : statement) :: _ -> None
          | ({
               kind =
                 Assign
                   ( { kind = PlaceLocal a; _ },
                     RvRef (({ kind = PlaceLocal x; _ } as px), (BMut | BTwoPhaseMut), _) );
               _;
             } as st)
            :: rest ->
              (* The locals that hold the borrow, from it to the loop *)
              let chain =
                List.fold_left
                  (fun chain (st : statement) ->
                    match defined st with
                    | Some y when not (LocalId.Set.is_empty (LocalId.Set.inter (mentioned st) chain)) ->
                        LocalId.Set.add y chain
                    | _ -> chain)
                  (LocalId.Set.singleton a) seen
              in
              let used_after = mentioned_deep after in
              let used_in_loop = mentioned_deep loop_body.statements in
              if
                LocalId.Set.is_empty (LocalId.Set.inter chain used_after)
                && not (LocalId.Set.is_empty (LocalId.Set.inter chain used_in_loop))
                && not (LocalId.Set.mem x used_in_loop)
              then Some (x, px.ty)
              else find (st :: seen) rest
          | st :: rest -> find (st :: seen) rest
        in
        find [] before
      in
      let rec tr_block (b : block) : block =
        { b with statements = go [] (List.map tr_sub b.statements) }
      and tr_sub (st : statement) : statement =
        match st.kind with
        | Loop l -> { st with kind = Loop (tr_block l) }
        | Switch (d, bl) -> { st with kind = Switch (d, List.map tr_block bl) }
        | _ -> st
      and go before = function
        | [] -> List.rev before
        | ({ kind = Loop l; span; _ } as st) :: rest -> (
            match borrowed_local before l rest with
            | Some (x, ty) ->
                changed := true;
                let place = { kind = PlaceLocal x; ty } in
                let rv, rty =
                  if !Config.shared_refs_as_values then (Use (Read place, NoRetag), ty)
                  else
                    ( RvRef (place, BShared, Constant mk_unit_const),
                      TRef (RErased, ty, RShared) )
                in
                let r = fresh span rty in
                go
                  (mk_st span (StorageDead r)
                  :: mk_st span (Assign ({ kind = PlaceLocal r; ty = rty }, rv))
                  :: mk_st span (StorageLive r)
                  :: st :: before)
                  rest
            | None -> go (st :: before) rest)
        | st :: rest -> go (st :: before) rest
      in
      let b = tr_block body.body in
      if not !changed then f
      else
        let locals = { body.locals with locals = !locals } in
        { f with body = StructuredBody { body with body = b; locals } }
  | _ -> f

let update_loops (crate : crate) (f : fun_decl) : fun_decl =
  let f0 = f in
  let f = hoist_loop_exits f in
  let f =
    match f.body with
    | StructuredBody body when loop_returns_need_flag body.body ->
        flag_loop_returns crate f
    | _ -> f
  in
  let span = f.item_meta.span in

  let visitor =
    object (self)
      inherit [_] map_statement as super

      (* [after]: the list of statements coming *after* this one in this block.

         We return:
         - the list of statements resulting from updating the current statement
         - the list of statements to put after and that are yet to be updated
           (the reason is that we might have moved some of those statements
           inside the current statement).
      *)
      method update_statement (depth : int) (st : statement)
          (after : statement list) : statement list * statement list =
        match st.kind with
        | Loop loop -> (
            (* Recursively update the loop.

               Note that doing this will raise an exception if we find a loop with
               an early return. *)
            try ([ { st with kind = self#visit_Loop (depth + 1) loop } ], after)
            with FoundStatement return_st ->
              (* An exception was raised: it means we found a return in the loop: attempt
                 to replace it with a break.

                 There are 2 cases:
                 - either the loop does not contain any break, in which case we
                   can simply replace the return with a break, and move the return
                   after the loop (this is transformation 1 above)
                 - or there is already a break in the loop: we can apply transformation 2
                   (resp., 3) if the statements after the loop end with a return (resp., a panic)
              *)
              let block_has_no_breaks (b : block) : bool =
                let visitor =
                  object
                    inherit [_] iter_statement
                    method! visit_Break _ _ = raise Found
                  end
                in
                try
                  visitor#visit_block () b;
                  true
                with Found -> false
              in
              if block_has_no_breaks loop then (* Transformation 1 *)
                let block_replace (b : block) : block =
                  let visitor =
                    object
                      inherit [_] map_statement
                      method! visit_Loop i loop = super#visit_Loop (i + 1) loop

                      method! visit_Return i =
                        [%sanity_check] span (i = 0);
                        (* Replace the return with a break *)
                        Break i
                    end
                  in
                  visitor#visit_block 0 b
                in
                let loop = block_replace loop in
                let loop : statement = { st with kind = Loop loop } in
                let loop = super#visit_statement depth loop in
                let return : statement =
                  {
                    span = st.span;
                    statement_id =
                      StatementId.zero (* we'll refresh this later *);
                    kind = Return;
                    comments_before = [];
                  }
                in
                ([ loop; return ], after)
              else
                (* Transformations 2 and 3 *)
                (* Check if the statements after the loop end with a return or a panic.
                   We output the statements with which to replace breaks.
                *)
                let rec decompose_after (after : statement list) :
                    statement list =
                  match after with
                  | [] ->
                      [%craise] span
                        "Early returns inside of loops are not supported yet"
                  | st :: after -> (
                      match st.kind with
                      | Return -> [ { st with kind = Break 0 } ]
                      | Panic _ | UnwindTerminate _ | UndefinedBehavior ->
                          [ st ]
                      | _ -> st :: decompose_after after)
                in
                let after = decompose_after after in
                let replace (st : statement) : statement list =
                  match st.kind with
                  | Return ->
                      (* Replace the return with a break *)
                      [ { st with kind = Break 0 } ]
                  | Break i ->
                      (* Move the statements [after] before the break *)
                      [%cassert] span (i = 0)
                        "Breaks to outer loops are not supported yet";
                      after
                  | _ -> [ st ]
                in

                let block_visitor =
                  object (self)
                    inherit [_] map_statement_base as super

                    method! visit_Loop depth loop =
                      super#visit_Loop (depth + 1) loop

                    method! visit_block depth b =
                      (* Only replace if the depth is 0 (it means we haven't dived
                         into an inner loop) *)
                      if depth = 0 then
                        let update st =
                          replace (self#visit_statement depth st)
                        in
                        {
                          b with
                          statements =
                            List.flatten (List.map update b.statements);
                        }
                      else b
                  end
                in

                let loop = block_visitor#visit_block 0 loop in
                let loop : statement = { st with kind = Loop loop } in
                let loop = super#visit_statement depth loop in
                ([ loop; return_st ], []))
        | _ -> ([ self#visit_statement depth st ], after)

      method! visit_block depth (block : block) : block =
        let rec update (stl : statement list) : statement list =
          match stl with
          | [] -> []
          | st :: stl ->
              let stl0, stl1 = self#update_statement depth st stl in
              stl0 @ update stl1
        in
        { block with statements = update block.statements }

      method! visit_Break depth i =
        [%cassert] span (i = 0) "Breaks to outer loops are not supported yet";
        super#visit_Break depth i

      method! visit_Continue depth i =
        [%cassert] span (i = 0) "Continue to outer loops are not supported yet";
        super#visit_Continue depth i

      method! visit_statement depth st =
        match st.kind with
        | Return ->
            [%cassert] span (depth <= 1)
              "Returns inside of nested loops are not supported yet";
            (* If we are inside a loop we need to get rid of the return.

               Note that raising an exception containing the full return
               statement allows us to use its span when moving it after the loop. *)
            if depth = 1 then raise (FoundStatement st) else st
        | _ -> super#visit_statement depth st

      method! visit_Return _ =
        (* The Return case should have been caught by the [visit_statement] method *)
        [%internal_error] span
    end
  in

  (* Map  *)
  let body =
    match f.body with
    | StructuredBody body ->
        StructuredBody { body with body = visitor#visit_block 0 body.body }
    | other -> other
  in

  let f : fun_decl = { f with body } in
  [%ldebug
    let env = Print.crate_to_fmt_env crate in
    "Before/after [update_loops]:\n"
    ^ Print.fun_decl_to_string env "" " " f0
    ^ "\n\n"
    ^ Print.fun_decl_to_string env "" " " f];
  f

(** Inline what comes after an [if then else], a [switch] or a [match], etc.
    under certain conditions, to prevent useless joins from being performed by
    the symbolic execution.

    The main goal of this pass is to improve the quality of the generated code.
*)
let remove_useless_joins (crate : crate) (f : fun_decl) : fun_decl =
  let f0 = f in

  let rec update_block (to_inline : statement list) (block : block) :
      bool * block =
    let can_inline, statements = update_statements to_inline block.statements in
    (can_inline, { block with statements })
  and update_statements (to_inline : statement list) (ls : statement list) :
      bool * statement list =
    match ls with
    | [] -> (true, to_inline)
    | st :: ls -> (
        [%ldebug
          "ls:\n"
          ^ Print.list_to_string ~sep:"\n" (statement_to_string crate) ls];
        let can_inline, ls = update_statements to_inline ls in
        match st.kind with
        | Nop | StorageLive _ | StorageDead _ | PlaceMention _ | Borrowck _
        | Drop (_, _, _, _) -> (can_inline, st :: ls)
        | Panic _
        | UnwindTerminate _
        | UndefinedBehavior
        | Return
        | UnwindResume
        | Break _
        | Continue _ -> (true, [ st ])
        | Switch (data, branches) ->
            [%ldebug "Switch: can_inline: " ^ Print.bool_to_string can_inline];
            (* Attempt to inline inside the body *)
            let to_inline, ls = if can_inline then (ls, []) else ([], ls) in
            let update b = snd (update_block to_inline b) in
            let branches = List.map update branches in
            let ls = { st with kind = Switch (data, branches) } :: ls in
            [%ldebug
              "after updating the switch:\n"
              ^ Print.list_to_string ~sep:"\n" (statement_to_string crate) ls];
            (false, ls)
        | Loop loop ->
            (* Update the inside of the loop *)
            (false, { st with kind = Loop (snd (update_block [] loop)) } :: ls)
        | Assign (_, rv) -> (
            (* We allow inlining some assignments (otherwise the pass is too restrictive) *)
            match rv with
            | Use _ | RvRef _ | RawPtr _ | NullaryOp _ | Aggregate _ ->
                (can_inline, st :: ls)
            | BinaryOp _ | UnaryOp _ | Discriminant _ | Repeat _ ->
                (false, st :: ls))
        | SetDiscriminant _ | Assert (_, _, _) | Call (_, _, _) ->
            (false, st :: ls)
        | _ ->
            [%craise] st.span
              ("unsupported statement: " ^ show_statement_kind st.kind))
  in

  let body =
    match f.body with
    | StructuredBody body ->
        StructuredBody { body with body = snd (update_block [] body.body) }
    | other -> other
  in

  let f : fun_decl = { f with body } in
  [%ldebug
    let env = Print.crate_to_fmt_env crate in
    "Before/after [remove_useless_joins]:\n"
    ^ Print.fun_decl_to_string env "" " " f0
    ^ "\n\n"
    ^ Print.fun_decl_to_string env "" " " f];
  f

(** Remove the use of shallow borrows and the storage live/dead instructions.

    Storage live/dead instructions are not used by the symbolic/concrete
    interpreter, so we can safely remove them.

    Shallow borrows are used in early versions of MIR for the sole use of the
    borrow checker (they have no runtime semantics). They are used to prevent
    match guards from changing a discriminant that is being matched on.

    For instance, let's consider the following Rust code:
    {[
      let mut x = (true, true);
      match x {
          (false, _) => 1,
          (true, _) if { x.0 = false; false } => 0,
          (_, true) => 2,
          (true, _) => 3,
      }
    ]}

    If this code was allowed, it would reach an `unreachable_unchecked` code
    path. Rust disallows this by adding a shallow borrow of each place whose
    discriminant is read, and a fake (removed before codegen) read of that
    borrow.

    We discard these in Aeneas. This does allow more code to pass the
    borrow-checker, but the UB is still correctly caught by the
    evaluator/translation hence the translation is still sound. *)
let remove_shallow_borrows_storage_live_dead (crate : crate) (f : fun_decl) :
    fun_decl =
  let f0 = f in
  let filter_in_body (argument_locals : LocalId.Set.t) (body : block) : block =
    let filtered = ref LocalId.Set.empty in

    let filter_shallow (st : statement) : statement list =
      match st.kind with
      | Assign (p, rv) -> (
          match (p.kind, rv) with
          | PlaceLocal var_id, RvRef (_, BShallow, _) ->
              (* Filter *)
              filtered := LocalId.Set.add var_id !filtered;
              []
          | _ -> [ st ])
      | _ -> [ st ]
    in

    let filter_storage (st : statement) : statement list =
      match st.kind with
      | StorageLive _ | Borrowck _ -> []
      | StorageDead loc
        when LocalId.Set.mem loc !filtered
             || LocalId.Set.mem loc argument_locals -> []
      | _ -> [ st ]
    in

    (* Filter the variables *)
    let body = map_statement filter_shallow body in
    let body = map_statement filter_storage body in

    (* Check that the filtered variables have completely disappeared from the body *)
    let check_visitor =
      object
        inherit [_] iter_statement as super

        (* Remember the span of the statement we enter *)
        method! visit_statement _ st = super#visit_statement st.span st

        method! visit_local_id span id =
          [%cassert] span
            (not (LocalId.Set.mem id !filtered))
            "Filtered variables should have completely disappeared from the \
             body"
      end
    in
    check_visitor#visit_block body.span body;

    (* Return the updated body *)
    body
  in

  let body =
    match f.body with
    | StructuredBody body ->
        let argument_locals =
          body.locals.locals |> List.tl
          |> Collections.List.prefix body.locals.arg_count
          |> List.map (fun (var : local) -> var.index)
          |> LocalId.Set.of_list
        in
        StructuredBody
          { body with body = filter_in_body argument_locals body.body }
    | other -> other
  in
  let f = { f with body } in
  [%ldebug
    let env = Print.crate_to_fmt_env crate in
    "Before/after [remove_shallow_borrows]:\n"
    ^ Print.fun_decl_to_string env "" " " f0
    ^ "\n\n"
    ^ Print.fun_decl_to_string env "" " " f];
  f

(** Strip unnecessary [PeTarget] suffixes from function and type names.

    Multi-target extraction appends [PeTarget] to per-target item names to
    disambiguate items that exist for multiple targets.

    For functions: if the function is not behind a target dispatch (its [src] is
    NOT [TargetDependentFun]), there is no ambiguity (the function is not used
    for several targets), so we remove the suffix.

    For types there is no notion of dispatch, meaning we can't use the item
    source. Instead, we compute a multi-set of base names (names without the
    [PeTarget] suffix) if a type has a suffix but its base name only appears
    once, it means there is no collision and the suffix is unnecessary. *)
let strip_unnecessary_target_suffixes (crate : crate) : crate =
  let module NameMap = Map.Make (struct
    type t = Types.name

    let compare = Types.compare_name
  end) in
  let add_name acc name =
    let base = strip_target_suffix name in
    let count =
      match NameMap.find_opt base acc with
      | Some n -> n
      | None -> 0
    in
    NameMap.add base (count + 1) acc
  in
  let get_name base_counts name =
    let base = strip_target_suffix name in
    if base = name then name
    else
      let count =
        match NameMap.find_opt base base_counts with
        | Some n -> n
        | None -> 0
      in
      if count <= 1 then base else name
  in
  (* --- Functions --- *)
  (* We also count how many non-dispatch functions share a base name.

     We shouldn't need to do this, but have to do it because of:
     https://github.com/AeneasVerif/charon/issues/1158

     Generally speaking it's a good way of being defensive against Charon's
     deduplication bugs.
  *)
  let fun_base_counts =
    FunDeclId.Map.fold
      (fun _ (f : fun_decl) acc ->
        match f.src with
        | TargetDependentFun _ -> acc
        | _ -> add_name acc f.item_meta.name)
      crate.fun_decls NameMap.empty
  in
  let fun_decls =
    FunDeclId.Map.map
      (fun (f : fun_decl) ->
        match f.src with
        | TargetDependentFun _ -> f
        | _ ->
            let name = get_name fun_base_counts f.item_meta.name in
            { f with item_meta = { f.item_meta with name } })
      crate.fun_decls
  in
  (* --- Types: strip PeTarget when the base name is unique --- *)
  let type_base_counts =
    TypeDeclId.Map.fold
      (fun _ (td : type_decl) acc -> add_name acc td.item_meta.name)
      crate.type_decls NameMap.empty
  in
  let type_decls =
    TypeDeclId.Map.map
      (fun (td : type_decl) ->
        let name = get_name type_base_counts td.item_meta.name in
        { td with item_meta = { td.item_meta with name } })
      crate.type_decls
  in
  { crate with fun_decls; type_decls }

(** Remove all occurrences of certain compiler-internal marker traits.

    These traits have no semantic content relevant to verification:
    - [Sized], [MetaSized], [PointeeSized]: type size plumbing
    - [Destruct]: carries drop information
    - [Pointee], [Thin]: pointer metadata plumbing
    - [Send], [Sync]: thread-safety markers
    - [Unpin]: pin-projection marker
    - [Tuple]: identifies tuples for use in the [Fn] family of traits
    - [TrivialClone]: internal marker trait used for some optimizations
    - [Allocator]: unstable API for custom allocators, present on Box/Vec/etc
      but not exposed to stable users

    When we will actually need to reason about these, we will capture their
    semantic content through separation logic predicates.

    We filter out the trait declarations, their impls, their associated items,
    and all references (trait refs, clauses, type constraints, parent clauses).
*)
let filter_marker_traits (crate : crate) : crate =
  let pats =
    List.map NameMatcher.parse_pattern
      [
        "core::marker::Sized";
        "core::marker::MetaSized";
        "core::marker::PointeeSized";
        "core::marker::Destruct";
        "core::ptr::metadata::Pointee";
        "core::ptr::metadata::Thin";
        "core::marker::Send";
        "core::marker::Sync";
        "core::marker::Unpin";
        "core::marker::Tuple";
        "core::clone::TrivialClone";
        "core::alloc::Allocator";
      ]
  in
  (* Collect the trait decl ids to filter *)
  let filtered_ids =
    TraitDeclId.Map.fold
      (fun id (decl : trait_decl) acc ->
        if
          List.exists
            (fun pat -> ExtractName.match_name crate pat decl.item_meta.name)
            pats
        then TraitDeclId.TreeSet.add id acc
        else acc)
      crate.trait_decls TraitDeclId.TreeSet.empty
  in
  if TraitDeclId.TreeSet.is_empty filtered_ids then crate
  else
    let is_filtered_id id = TraitDeclId.TreeSet.mem id filtered_ids in
    let is_filtered_ref (tr : poly_trait_ref) : bool =
      is_filtered_id tr.binder_value.trait_decl_ref.id
    in
    let is_filtered_clause (clause : trait_param) : bool =
      is_filtered_id clause.trait.binder_value.id
    in
    let check_not_filtered_type_constraint
        (c : trait_type_constraint region_binder) : unit =
      if is_filtered_id c.binder_value.trait_ref.trait_decl_ref.id then
        let span = c.binder_value.trait_ref.trait_decl_ref in
        [%craise_opt_span] None
          ("Unexpected trait type constraint referencing a filtered marker \
            trait (id: "
          ^ TraitDeclId.to_string span.id
          ^ ")")
    in
    (* Remove the trait decls and their impls from declarations and maps *)
    let filtered_impl_ids =
      TraitImplId.Map.fold
        (fun id (impl : trait_impl) acc ->
          if is_filtered_id impl.impl_trait.id then
            TraitImplId.TreeSet.add id acc
          else acc)
        crate.trait_impls TraitImplId.TreeSet.empty
    in
    let fun_source_is_filtered (src : fun_source) : bool =
      match src with
      | TraitDefaultFun (trait_ref, _) -> is_filtered_id trait_ref.id
      | TraitImplFun (impl_ref, trait_ref, _, _) ->
          TraitImplId.TreeSet.mem impl_ref.id filtered_impl_ids
          || is_filtered_id trait_ref.id
      | _ -> false
    in
    let global_source_is_filtered (src : global_source) : bool =
      match src with
      | TraitDefaultGlobal (trait_ref, _) -> is_filtered_id trait_ref.id
      | TraitImplGlobal (impl_ref, trait_ref, _, _) ->
          TraitImplId.TreeSet.mem impl_ref.id filtered_impl_ids
          || is_filtered_id trait_ref.id
      | _ -> false
    in
    let filtered_global_ids =
      GlobalDeclId.Map.fold
        (fun id (decl : global_decl) acc ->
          if global_source_is_filtered decl.src then
            GlobalDeclId.TreeSet.add id acc
          else acc)
        crate.global_decls GlobalDeclId.TreeSet.empty
    in
    let filtered_fun_ids =
      FunDeclId.Map.fold
        (fun id (decl : fun_decl) acc ->
          let initializer_is_filtered =
            match fun_decl_global_initializer decl with
            | None -> false
            | Some global ->
                GlobalDeclId.TreeSet.mem global.id filtered_global_ids
          in
          if fun_source_is_filtered decl.src || initializer_is_filtered then
            FunDeclId.TreeSet.add id acc
          else acc)
        crate.fun_decls FunDeclId.TreeSet.empty
    in
    let declarations =
      List.filter_map
        (fun (g : declaration_group) ->
          match g with
          | TraitDeclGroup (NonRecGroup id) ->
              if is_filtered_id id then None else Some g
          | TraitDeclGroup (RecGroup ids) ->
              let ids = List.filter (fun id -> not (is_filtered_id id)) ids in
              if ids <> [] then Some (TraitDeclGroup (RecGroup ids)) else None
          | TraitImplGroup (NonRecGroup id) ->
              if TraitImplId.TreeSet.mem id filtered_impl_ids then None
              else Some g
          | TraitImplGroup (RecGroup ids) ->
              let ids =
                List.filter
                  (fun id -> not (TraitImplId.TreeSet.mem id filtered_impl_ids))
                  ids
              in
              if ids <> [] then Some (TraitImplGroup (RecGroup ids)) else None
          | FunGroup (NonRecGroup id) ->
              if FunDeclId.TreeSet.mem id filtered_fun_ids then None else Some g
          | FunGroup (RecGroup ids) ->
              let ids =
                List.filter
                  (fun id -> not (FunDeclId.TreeSet.mem id filtered_fun_ids))
                  ids
              in
              if ids <> [] then Some (FunGroup (RecGroup ids)) else None
          | GlobalGroup (NonRecGroup id) ->
              if GlobalDeclId.TreeSet.mem id filtered_global_ids then None
              else Some g
          | GlobalGroup (RecGroup ids) ->
              let ids =
                List.filter
                  (fun id ->
                    not (GlobalDeclId.TreeSet.mem id filtered_global_ids))
                  ids
              in
              if ids <> [] then Some (GlobalGroup (RecGroup ids)) else None
          | MixedGroup g -> (
              let is_filtered_item (id : item_id) =
                match id with
                | IdFun id -> FunDeclId.TreeSet.mem id filtered_fun_ids
                | IdGlobal id -> GlobalDeclId.TreeSet.mem id filtered_global_ids
                | IdTraitDecl id -> is_filtered_id id
                | IdTraitImpl id -> TraitImplId.TreeSet.mem id filtered_impl_ids
                | _ -> false
              in
              match g with
              | NonRecGroup id ->
                  if is_filtered_item id then None else Some (MixedGroup g)
              | RecGroup ids ->
                  let ids =
                    List.filter (fun id -> not (is_filtered_item id)) ids
                  in
                  if ids <> [] then Some (MixedGroup (RecGroup ids)) else None)
          | _ -> Some g)
        (Option.get crate.declarations)
    in
    let trait_decls =
      TraitDeclId.Map.filter
        (fun id _ -> not (is_filtered_id id))
        crate.trait_decls
    in
    let trait_impls =
      TraitImplId.Map.filter
        (fun id _ -> not (TraitImplId.TreeSet.mem id filtered_impl_ids))
        crate.trait_impls
    in
    let global_decls =
      GlobalDeclId.Map.filter
        (fun id _ -> not (GlobalDeclId.TreeSet.mem id filtered_global_ids))
        crate.global_decls
    in
    let fun_decls =
      FunDeclId.Map.filter
        (fun id _ -> not (FunDeclId.TreeSet.mem id filtered_fun_ids))
        crate.fun_decls
    in
    let crate =
      {
        crate with
        declarations = Some declarations;
        trait_decls;
        trait_impls;
        global_decls;
        fun_decls;
      }
    in
    let visitor =
      object (self)
        inherit [_] map_crate as super

        method! visit_generic_args env (args : generic_args) =
          let args = super#visit_generic_args env args in
          {
            args with
            trait_refs =
              List.filter (fun tr -> not (is_filtered_ref tr)) args.trait_refs;
          }

        method! visit_generic_params env (params : generic_params) =
          let params = super#visit_generic_params env params in
          List.iter check_not_filtered_type_constraint
            params.trait_type_constraints;
          {
            params with
            trait_clauses =
              List.filter
                (fun c -> not (is_filtered_clause c))
                params.trait_clauses;
          }

        method! visit_trait_ref_kind env (kind : trait_ref_kind) =
          match kind with
          | BuiltinOrAuto (data, parent_refs, types, vtable) ->
              let parent_refs =
                List.filter (fun tr -> not (is_filtered_ref tr)) parent_refs
              in
              let parent_refs =
                List.map
                  (self#visit_region_binder self#visit_trait_ref env)
                  parent_refs
              in
              let types =
                AssocTypeId.Map.map
                  (fun t -> self#visit_trait_assoc_ty_impl env t)
                  types
              in
              let vtable = Option.map (self#visit_global_decl_ref env) vtable in
              BuiltinOrAuto (data, parent_refs, types, vtable)
          | _ -> super#visit_trait_ref_kind env kind

        method! visit_trait_decl env (decl : trait_decl) =
          let decl = super#visit_trait_decl env decl in
          {
            decl with
            implied_clauses =
              List.filter
                (fun c -> not (is_filtered_clause c))
                decl.implied_clauses;
          }

        method! visit_trait_impl env (impl_ : trait_impl) =
          let impl_ = super#visit_trait_impl env impl_ in
          {
            impl_ with
            implied_trait_refs =
              List.filter
                (fun tr -> not (is_filtered_ref tr))
                impl_.implied_trait_refs;
          }
      end
    in
    visitor#visit_crate () crate

(* Remove the type aliases from the type declarations and declaration groups *)
let filter_type_aliases (crate : crate) : crate =
  let type_decl_is_alias (ty : type_decl) =
    match ty.kind with
    | Alias _ -> true
    | _ -> false
  in
  (* Whether the declaration group has a single entry that is a type alias.
     Type aliases should not be in recursive groups so we also ensure this doesn't
     happen. *)
  let decl_group_is_single_alias = function
    | TypeGroup (NonRecGroup id) ->
        type_decl_is_alias (TypeDeclId.Map.find id crate.type_decls)
    | TypeGroup (RecGroup ids) ->
        List.iter
          (fun id ->
            let ty = TypeDeclId.Map.find id crate.type_decls in
            if type_decl_is_alias ty then
              [%craise] ty.item_meta.span
                "found a type alias within a recursive group; this is \
                 unexpected")
          ids;
        false
    | _ -> false
  in
  {
    crate with
    type_decls =
      TypeDeclId.Map.filter
        (fun _id ty -> not (type_decl_is_alias ty))
        crate.type_decls;
    declarations =
      Some
        (List.filter
           (fun decl -> not (decl_group_is_single_alias decl))
           (Option.get crate.declarations));
  }

(** Refresh the statement ids to make sure they are unique *)
let refresh_statement_ids (_ : crate) (f : fun_decl) : fun_decl =
  (* Map  *)
  let body =
    match f.body with
    | StructuredBody body ->
        let _, gen_id = StatementId.fresh_stateful_generator () in

        (* Visit the rvalue *)
        let visitor =
          object
            inherit [_] map_statement
            method! visit_statement_id _ _ = gen_id ()
          end
        in

        StructuredBody { body with body = visitor#visit_block () body.body }
    | other -> other
  in
  { f with body }

(** We simplify statements of the shape:
    {[
      x := from_str<'_>(const ("Error"));
      StorageDead ...;
      panic(core::panicking::panic_fmt)

        ~>

      panic(core::panicking::panic_fmt)
    ]}

    as well as:
    {[
      s := &promoted_const;
      x := from_str<'_>(move s);
      StorageDead ...;
      panic(core::panicking::panic_fmt)

        ~>

      panic(core::panicking::panic_fmt)
    ]}

    TODO: remove *)
let simplify_panics (crate : crate) (f : fun_decl) : fun_decl =
  let pats =
    [
      "core::fmt::{core::fmt::Arguments<'a>}::from_str";
      "core::fmt::{core::fmt::Arguments<'a>}::from_str_nonconst";
    ]
  in
  let pats = List.map (fun p -> (NameMatcher.parse_pattern p, ())) pats in
  (* TODO: we shouldn't need to use a names map *)
  let names_map = NameMatcher.NameMatcherMap.of_list pats in
  let match_ctx = Charon.NameMatcher.ctx_from_crate crate in
  let is_from_str (d : fun_decl) =
    let config = ExtractName.default_match_config in
    NameMatcher.NameMatcherMap.mem match_ctx config d.item_meta.name names_map
  in

  let visitor =
    object (self)
      inherit [_] map_statement

      method! visit_block env (block : block) =
        let is_from_str_call (st : statement) : bool =
          match st.kind with
          | Call ({ func = FnOpRegular { kind = Fun fid; _ }; _ }, _, _) -> (
              match FunDeclId.Map.find_opt fid crate.fun_decls with
              | Some decl -> is_from_str decl
              | None -> false)
          | _ -> false
        in

        let rec skip_storage_dead (stl : statement list) : statement list =
          match stl with
          | st :: stl -> (
              match st.kind with
              | StorageDead _ -> skip_storage_dead stl
              | _ -> st :: stl)
          | [] -> []
        in

        let is_str_global_ref (st : statement) : bool =
          match st.kind with
          | Assign
              ( _,
                RvRef
                  ( {
                      kind = PlaceGlobal _;
                      ty = TAdt { builtin = Some TStr; _ };
                    },
                    _,
                    _ ) ) -> true
          | _ -> false
        in

        let rec update (stl : statement list) : statement list =
          match stl with
          | [] -> []
          | st_str :: st0 :: stl
            when is_str_global_ref st_str && is_from_str_call st0 -> (
              match skip_storage_dead stl with
              | ({ kind = Panic _; _ } as st1) :: stl1 ->
                  self#visit_statement env st1 :: update stl1
              | _ -> self#visit_statement env st_str :: update (st0 :: stl))
          | st0 :: stl when is_from_str_call st0 -> (
              match skip_storage_dead stl with
              | st1 :: stl1 -> (
                  match st1.kind with
                  | Panic _ -> self#visit_statement env st1 :: update stl1
                  | _ -> self#visit_statement env st0 :: update stl)
              | [] -> self#visit_statement env st0 :: update stl)
          | st0 :: stl -> self#visit_statement env st0 :: update stl
        in
        { block with statements = update block.statements }
    end
  in

  let body =
    match f.body with
    | StructuredBody body ->
        StructuredBody { body with body = visitor#visit_block () body.body }
    | other -> other
  in
  { f with body }

(** This micro-pass introduces intermediate assignments to access the global
    values in order to simplify the semantics.

    Whenever we access a constant, we introduce a shared borrow and a
    dereference. Ex.:

    {[
      let x = copy C;

        ~~>

      let tmp = &C;
      let x = copy *C;
    ]}

    Remark: we use the crate to lookup the type of the globals.

    TODO: generalize the evaluation of globals in the symbolic interpreter. *)
let decompose_global_accesses (crate : crate) (f : fun_decl) : fun_decl =
  (* Map  *)
  let body =
    match f.body with
    | StructuredBody body -> (
        let new_locals = ref [] in
        let _, gen =
          LocalId.mk_stateful_generator_starting_at_id
            (LocalId.of_int (List.length body.locals.locals))
        in
        let fresh_local ty =
          let local =
            {
              index = gen ();
              (* The types of the locals must have erased regions (this
                 includes the static region) *)
              local_ty = TypesUtils.ty_erase_regions ty;
              name = None;
              span = f.item_meta.span;
              is_mutable = true;
              borrowck_constraints = [];
              drop_flag_for = None;
            }
          in
          new_locals := local :: !new_locals;
          local.index
        in

        (* Function to decompose the operands in a statement *)
        let decompose_in_statement (st : statement) : statement list =
          let span = st.span in
          let new_statements = ref [] in

          (* Visit the rvalue *)
          let visitor =
            object
              inherit [_] map_statement as super
              method! visit_place _ p = super#visit_place p.ty p

              method! visit_PlaceGlobal ty gref =
                (* Compute the type of the reference *)
                let ref_ty = TRef (RErased, ty, RShared) in

                (* Introduce the intermediate reference *)
                let local_id =
                  let local_id = fresh_local ref_ty in
                  let metadata = Constant mk_unit_const in
                  let st =
                    {
                      span;
                      statement_id = StatementId.zero;
                      kind =
                        Assign
                          ( { kind = PlaceLocal local_id; ty = ref_ty },
                            RvRef
                              ( { kind = PlaceGlobal gref; ty },
                                BShared,
                                metadata ) );
                      comments_before = [];
                    }
                  in
                  new_statements := st :: !new_statements;
                  local_id
                in

                (* Finally we can update the place *)
                PlaceProjection
                  ({ kind = PlaceLocal local_id; ty = ref_ty }, Deref)
            end
          in

          let kind =
            match st.kind with
            | Assign (lv, rv) -> Assign (lv, visitor#visit_rvalue mk_unit_ty rv)
            | Assert (({ cond; _ } as assertion), on_failure, on_unwind) ->
                let cond = visitor#visit_operand mk_unit_ty cond in
                Assert ({ assertion with cond }, on_failure, on_unwind)
            | Call (({ func; args; _ } as call), dest, on_unwind) ->
                let func = visitor#visit_fn_operand mk_unit_ty func in
                let args = List.map (visitor#visit_operand mk_unit_ty) args in
                Call ({ call with func; args }, dest, on_unwind)
            | SetDiscriminant _ | StorageLive _ | StorageDead _ | PlaceMention _
            | Drop (_, _, _, _)
            | Panic _
            | UnwindTerminate _
            | UndefinedBehavior
            | Return
            | UnwindResume
            | Break _
            | Continue _
            | Nop
            | Switch _
            | Loop _ -> st.kind
            | _ ->
                [%craise] st.span
                  ("unsupported statement: " ^ show_statement_kind st.kind)
          in
          let st = { st with kind } in

          List.rev (st :: !new_statements)
        in

        (* Visit all the statements and decompose the operands *)
        try
          let body_body = map_statement decompose_in_statement body.body in
          StructuredBody
            {
              body with
              body = body_body;
              locals =
                {
                  body.locals with
                  locals = body.locals.locals @ List.rev !new_locals;
                };
            }
        with CFailure error ->
          let mctx = Charon.NameMatcher.ctx_from_crate crate in
          let fmt_env = Print.crate_to_fmt_env crate in
          let name = Print.name_to_string fmt_env f.item_meta.name in
          let name_pattern =
            try
              let c : Charon.NameMatcher.to_pat_config =
                {
                  tgt = TkPattern;
                  use_trait_decl_refs = ExtractName.match_with_trait_decl_refs;
                }
              in
              let pat =
                LlbcAstUtils.name_to_pattern (Some f.item_meta.span) mctx c
                  f.item_meta.name
              in
              Charon.NameMatcher.pattern_to_string { tgt = TkPattern } pat
            with CFailure _ ->
              "(could not compute the name pattern due to a different error)"
          in
          [%save_error_opt_span] error.span
            ("Failure when pre- processing: " ^ name
           ^ "; ignoring its body.\nName pattern: '" ^ name_pattern ^ "'");
          OpaqueBody)
    | other -> other
  in
  { f with body }

(** Charon introduces vtables for the traits which support dyn. We do not want
    to translate the corresponding type and global declarations. Moreover, the
    presence of those declarations leads to mutually recursive groups of traits
    and types. This micro-pass filters these definitions. *)
let remove_vtables (crate : crate) : crate =
  let global_src_is_vtable (src : global_source) : bool =
    match src with
    | VTableInstanceGlobal _ -> true
    | _ -> false
  in
  let fun_src_is_vtable (src : fun_source) : bool =
    match src with
    | VTableShimFun -> true
    | GlobalInitializerFun global -> (
        match GlobalDeclId.Map.find_opt global.id crate.global_decls with
        | Some global -> global_src_is_vtable global.src
        | None -> false)
    | _ -> false
  in
  let type_src_is_vtable (src : type_source) : bool =
    match src with
    | VTableType _ -> true
    | _ -> false
  in

  (* Filter the groups.

     We detect mixed groups which combine trait declarations and their corresponding
     vtable types, and remove the vtable types (and convert the group to a homogeneous
     group if possible). We also filter the globals (and the functions corresponding
     to their implementation) introduced for the vtables.
  *)
  let declarations =
    List.filter_map
      (fun (g : declaration_group) ->
        match g with
        | GlobalGroup g -> (
            (* Filter the vtables *)
            let keep (id : global_decl_id) : bool =
              match GlobalDeclId.Map.find_opt id crate.global_decls with
              | None -> true
              | Some d -> not (global_src_is_vtable d.src)
            in
            match g with
            | RecGroup ids ->
                let ids = List.filter keep ids in
                if ids <> [] then Some (GlobalGroup (RecGroup ids)) else None
            | NonRecGroup id ->
                if keep id then Some (GlobalGroup (NonRecGroup id)) else None)
        | FunGroup g -> (
            (* Filter the vtables *)
            let keep (id : fun_decl_id) : bool =
              match FunDeclId.Map.find_opt id crate.fun_decls with
              | None -> true
              | Some d -> not (fun_src_is_vtable d.src)
            in
            match g with
            | RecGroup ids ->
                let ids = List.filter keep ids in
                if ids <> [] then Some (FunGroup (RecGroup ids)) else None
            | NonRecGroup id ->
                if keep id then Some (FunGroup (NonRecGroup id)) else None)
        | TypeGroup g -> (
            (* Filter the vtables *)
            let keep (id : type_decl_id) : bool =
              match TypeDeclId.Map.find_opt id crate.type_decls with
              | None -> true
              | Some d -> not (type_src_is_vtable d.src)
            in
            match g with
            | RecGroup ids ->
                let ids = List.filter keep ids in
                if ids <> [] then Some (TypeGroup (RecGroup ids)) else None
            | NonRecGroup id ->
                if keep id then Some (TypeGroup (NonRecGroup id)) else None)
        | MixedGroup g -> (
            (* If the group is a mutually recursive group, filter the vtable types
               and check if the resulting group is only made of trait declarations.

               TODO: we should check whether the resulting group is recursive or not.
            *)
            match g with
            | RecGroup ids ->
                let keep (id : type_decl_id) : bool =
                  match TypeDeclId.Map.find_opt id crate.type_decls with
                  | None -> true
                  | Some d -> not (type_src_is_vtable d.src)
                in
                let ids =
                  List.filter
                    (fun (id : item_id) ->
                      match id with
                      | IdType id -> keep id
                      | _ -> true)
                    ids
                in
                (* Note that the resulting group shouldn't be empty, but we can
                   still support this case *)
                if ids = [] then None
                else if
                  List.for_all
                    (fun (id : item_id) ->
                      match id with
                      | IdTraitDecl _ -> true
                      | _ -> false)
                    ids
                then
                  (* There only remains trait ids *)
                  let ids =
                    List.map
                      (fun (id : item_id) ->
                        match id with
                        | IdTraitDecl id -> id
                        | _ -> raise (Failure "Unreachable"))
                      ids
                  in
                  (* If the resulting group is a singleton, check whether
                     it is recursive *)
                  match ids with
                  | [ id ] ->
                      let is_rec =
                        match TraitDeclId.Map.find_opt id crate.trait_decls with
                        | None ->
                            (* don't know so by default we consider it to be recursive *)
                            true
                        | Some d ->
                            (* We count the number of occurrences of the id of the trait
                             decl itself - if it's > 1 then it means it is recursive
                             (there is one occurrence for the [def_id] field) *)
                            let found = ref 0 in
                            let visitor =
                              object (self)
                                inherit [_] iter_trait_decl

                                method! visit_trait_ref_contents _
                                    { kind; trait_decl_ref = _ } =
                                  (* We ignore the [trait_decl_ref] which refer
                                     to the trait declaration itself if this is
                                     an occurrence of [Self] *)
                                  self#visit_trait_ref_kind () kind

                                method! visit_trait_decl_id _ id' =
                                  if id' = id then found := !found + 1
                              end
                            in
                            visitor#visit_trait_decl () { d with vtable = None };
                            !found > 1
                      in
                      if is_rec then Some (TraitDeclGroup (RecGroup [ id ]))
                      else Some (TraitDeclGroup (NonRecGroup id))
                  | _ -> Some (TraitDeclGroup (RecGroup ids))
                else Some (MixedGroup (RecGroup ids))
            | _ -> Some (MixedGroup g))
        | _ -> Some g)
      (Option.get crate.declarations)
  in

  (* *)
  let type_decls =
    TypeDeclId.Map.filter
      (fun _ (d : type_decl) -> not (type_src_is_vtable d.src))
      crate.type_decls
  in

  let global_decls =
    GlobalDeclId.Map.filter
      (fun _ (d : global_decl) -> not (global_src_is_vtable d.src))
      crate.global_decls
  in

  let fun_decls =
    FunDeclId.Map.filter
      (fun _ (d : fun_decl) -> not (fun_src_is_vtable d.src))
      crate.fun_decls
  in

  let trait_decls =
    TraitDeclId.Map.map
      (fun (d : trait_decl) ->
        (* Remove the vtable *)
        { d with vtable = None })
      crate.trait_decls
  in

  {
    crate with
    declarations = Some declarations;
    type_decls;
    global_decls;
    fun_decls;
    trait_decls;
  }

let name_is_valid (n : string) : bool =
  let is_valid_char c =
    (c >= 'a' && c <= 'z')
    || (c >= 'A' && c <= 'Z')
    || (c >= '0' && c <= '9')
    || c = '_'
  in
  String.for_all is_valid_char n

(** The basename introduced by Charon for impl types (see
    https://github.com/AeneasVerif/charon/issues/1013) is an invalid name: we
    detect this case here and use a valid name instead. As it only happens for
    inputs of type `impl Trait` we use `Impl` as a basename. *)
let rename_type_vars (crate : crate) : crate =
  let visitor =
    object
      inherit [_] map_crate as super

      method! visit_generic_params env generics =
        (* Explore the types and rename them *)
        let num_renames =
          List.length
            (List.filter
               (fun (p : type_param) -> not (name_is_valid p.name))
               generics.types)
        in
        let rename =
          if num_renames > 1 then (
            let index = ref 0 in
            fun () ->
              let i = !index in
              index := !index + 1;
              "Impl" ^ string_of_int i)
          else fun () -> "Impl"
        in
        let types =
          List.map
            (fun (p : type_param) ->
              let name = if name_is_valid p.name then p.name else rename () in
              { p with name })
            generics.types
        in
        super#visit_generic_params env { generics with types }
    end
  in
  visitor#visit_crate () crate

(** Whether a function is stateful by the user's configuration: it matches a
    pattern of {!Config.stateful_patterns}, or it is a method of a trait of
    {!Config.stateful_trait_patterns}. (Functions which call stateful
    functions are stateful too, which [FunsAnalysis] computes.) *)
let fun_is_stateful (crate : crate) (d : fun_decl) : bool =
  let match_name = ExtractName.match_name crate in
  let matches pats name =
    List.exists (fun p -> match_name (NameMatcher.parse_pattern p) name) pats
  in
  matches !Config.stateful_patterns d.item_meta.name
  ||
  match d.src with
  | TraitImplFun (_, trait_ref, _, _) | TraitDefaultFun (trait_ref, _) -> (
      match TraitDeclId.Map.find_opt trait_ref.id crate.trait_decls with
      | Some t -> matches !Config.stateful_trait_patterns t.item_meta.name
      | None -> false)
  | _ -> false

(** Specialize the opaque generic functions given with
    {!Config.specialized_patterns}: every call with concrete type arguments
    becomes a call to a new opaque function, the original instantiated with
    these types, named [<name>_<type names>]. *)
(* The specializations made so far, by original and type arguments, and their
   names: kept across the rounds of {!specialize_opaque_functions} *)
let specialized_cache : (fun_decl_id * ty list, fun_decl_id * int) Hashtbl.t =
  Hashtbl.create 16

let specialized_names : (string, unit) Hashtbl.t = Hashtbl.create 16

let specialize_functions_with ~(mono : bool) (crate : crate) : crate =
  if
    (not mono)
    && !Config.specialized_patterns = []
    && !Config.specialized_mut_patterns = []
    || mono
       && !Config.monomorphized_patterns = []
       && !Config.monomorphized_mut_patterns = []
  then crate
  else
    let match_name = ExtractName.match_name crate in
    let mono_pats = List.map NameMatcher.parse_pattern !Config.monomorphized_patterns in
    let mono_mut_pats =
      List.map NameMatcher.parse_pattern !Config.monomorphized_mut_patterns
    in
    let pats = List.map NameMatcher.parse_pattern !Config.specialized_patterns in
    let mut_pats =
      List.map NameMatcher.parse_pattern !Config.specialized_mut_patterns
    in
    let opaque_generic (d : fun_decl) =
      (match d.body with StructuredBody _ -> false | _ -> true)
      && d.generics.types <> []
    in
    (* Does a type hold a mutable borrow: a [&mut], a structure or enumeration
       with a field that does, or an opaque type with a region that is not known
       to be shared? *)
    let handle_pats =
      List.map NameMatcher.parse_pattern !Config.stateful_type_patterns
    in
    let is_handle (id : type_decl_id) =
      match TypeDeclId.Map.find_opt id crate.type_decls with
      | Some d -> List.exists (fun p -> match_name p d.item_meta.name) handle_pats
      | None -> false
    in
    (* State handles are indices into the state, not borrows *)
    let rec infected (seen : type_decl_id list) (ty : ty) : bool =
      match ty with
      | TAdt { id; builtin = None; _ } when is_handle id -> false
      | TRef (_, TAdt { id; builtin = None; _ }, RMut) when is_handle id -> false
      | TRef (_, _, RMut) -> true
      | TRef (_, t, RShared) -> infected seen t
      | TAdt { id; generics; builtin } -> (
          List.exists (infected seen) generics.types
          ||
          match builtin with
          | Some _ -> false
          | None -> (
              if List.mem id seen then false
              else
                let seen = id :: seen in
                match TypeDeclId.Map.find_opt id crate.type_decls with
                | None -> false
                | Some d -> (
                    match d.kind with
                    | Struct fields ->
                        List.exists (fun (f : field) -> infected seen f.field_ty) fields
                    | Enum variants ->
                        List.exists
                          (fun (v : variant) ->
                            List.exists (fun (f : field) -> infected seen f.field_ty) v.fields)
                          variants
                    | Opaque ->
                        List.exists
                          (fun (r : region_param) -> r.mutability <> LtShared)
                          d.generics.regions
                    | _ -> false)))
      | _ -> false
    in
    let is_closure_method (d : fun_decl) =
      match d.src with
      | TraitImplFun (impl_ref, _, _, _) -> (
          match TraitImplId.Map.find_opt impl_ref.id crate.trait_impls with
          | Some impl -> (
              match impl.impl_trait.generics.types with
              | TAdt { id; builtin = None; _ } :: _ -> (
                  match TypeDeclId.Map.find_opt id crate.type_decls with
                  | Some { src = ClosureType _; _ } -> true
                  | _ -> false)
              | _ -> false)
          | None -> false)
      | _ -> false
    in
    let to_specialize (d : fun_decl) (generics : generic_args) =
      if mono then
        (match d.body with StructuredBody _ -> true | _ -> false)
        && d.generics.types <> []
        && (List.exists (fun p -> match_name p d.item_meta.name) mono_pats
           || List.exists (fun p -> match_name p d.item_meta.name) mono_mut_pats
              && List.exists (infected []) generics.types
           (* The methods of closures: their bodies call what the closures
              capture, through the traits of their type parameters *)
           || is_closure_method d)
        (* The trait references must be closed too *)
        &&
        let found = ref false in
        let v =
          object
            inherit [_] iter_ty
            method! visit_Clause _ _ _ = found := true
            method! visit_TVar _ _ = found := true
          end
        in
        v#visit_generic_args () generics;
        not !found
      else
        opaque_generic d
        && (List.exists (fun p -> match_name p d.item_meta.name) pats
           || List.exists (fun p -> match_name p d.item_meta.name) mut_pats
              && List.exists (infected []) generics.types)
    in
    let next_id =
      ref
        (1
        + FunDeclId.Map.fold
            (fun id _ acc -> max acc (FunDeclId.to_int id))
            crate.fun_decls 0)
    in
    let rec ty_name (ty : ty) : string =
      match ty with
      | TAdt { id; generics; builtin = None } -> (
          let base =
            match TypeDeclId.Map.find_opt id crate.type_decls with
            | Some { src = ClosureType _; _ } -> "Closure"
            | Some d -> (
                match List.rev d.item_meta.name with
                | PeIdent (n, _) :: _ -> n
                | _ -> "T")
            | None -> "T"
          in
          base ^ String.concat "" (List.map ty_name generics.types))
      | TAdt { builtin = Some TTuple; generics; _ } ->
          "Tuple" ^ String.concat "" (List.map ty_name generics.types)
      | TScalar _ | TAdt _ ->
          let fmt_env = Print.crate_to_fmt_env crate in
          String.capitalize_ascii (Print.ty_to_string fmt_env ty)
      | TRef (_, t, RMut) -> "Mut" ^ ty_name t
      | TRef (_, t, RShared) -> "Ref" ^ ty_name t
      | TSlice (t, _) -> "Slice" ^ ty_name t
      | TArray (t, _, _) -> "Array" ^ ty_name t
      | _ -> "T"
    in
    (* The names given so far, to tell apart specializations whose types
       have the same name *)
    let used_names = specialized_names in
    let closed (ty : ty) : bool =
      let found = ref false in
      let v =
        object
          inherit [_] iter_ty
          method! visit_TVar _ _ = found := true
          method! visit_TTraitType _ _ _ _ = found := true
        end
      in
      v#visit_ty () ty;
      not !found
    in
    (* The specialized functions, by original and type arguments *)
    let specialized = specialized_cache in
    let new_decls = ref [] in
    let specialize (d : fun_decl) (generics : generic_args) : fun_decl_id * int =
      let erase_all =
        object
          inherit [_] map_ty
          method! visit_region _ _ = RErased
        end
      in
      let key = (d.def_id, List.map (erase_all#visit_ty ()) generics.types) in
      match Hashtbl.find_opt specialized key with
      | Some r -> r
      | None ->
          let id = FunDeclId.of_int !next_id in
          incr next_id;
          let regions =
            List.map (fun (r : region_param) -> RVar (Free r.index)) d.generics.regions
          in
          (* The regions in the type arguments (erased in a body) become one
             region parameter, after the original ones. One: the regions of
             the arguments are related by the instantiation (the items of an
             iterator over [&'a mut T] live in ['a], like the iterator), which
             the erased regions no longer show; with distinct regions, what is
             written through an item would not be given back to the
             iterator. *)
          let new_regions = ref [] in
          let index =
            RegionId.of_int
              (List.fold_left
                 (fun n (rp : region_param) -> max n (RegionId.to_int rp.index + 1))
                 0 d.generics.regions)
          in
          let fresh =
            object
              inherit [_] map_ty

              method! visit_region _ _ =
                if !new_regions = [] then
                  new_regions :=
                    [
                      {
                        index;
                        name = None;
                        variance = VaUnknown;
                        mutability = LtUnknown;
                        late_bound = false;
                      };
                    ];
                RVar (Free index)
            end
          in
          let types = List.map (fresh#visit_ty ()) generics.types in
          let subst =
            Charon.Substitute.make_subst_from_generics d.generics
              { generics with regions; types; trait_refs = generics.trait_refs }
              (UnknownTrait "specialize")
          in
          let signature =
            {
              d.signature with
              inputs = List.map (Substitute.ty_substitute subst) d.signature.inputs;
              output = Substitute.ty_substitute subst d.signature.output;
            }
          in
          let suffix = String.concat "" (List.map ty_name generics.types) in
          let suffix =
            let base = Print.name_to_string (Print.crate_to_fmt_env crate) d.item_meta.name ^ "_" ^ suffix in
            if not (Hashtbl.mem used_names base) then (Hashtbl.add used_names base (); suffix)
            else
              let rec next i =
                if Hashtbl.mem used_names (base ^ string_of_int i) then next (i + 1)
                else (Hashtbl.add used_names (base ^ string_of_int i) (); suffix ^ string_of_int i)
              in
              next 1
          in
          let name =
            match List.rev d.item_meta.name with
            | PeIdent (n, dis) :: rest -> List.rev (PeIdent (n ^ "_" ^ suffix, dis) :: rest)
            | _ -> d.item_meta.name @ [ PeIdent (suffix, Disambiguator.zero) ]
          in
          let decl =
            {
              def_id = id;
              item_meta = { d.item_meta with name };
              generics =
                {
                  regions = d.generics.regions @ List.rev !new_regions;
                  types = [];
                  const_generics = [];
                  trait_clauses = [];
                  trait_type_constraints = [];
                  (* They may mention the type parameters *)
                  outlives = [];
                };
              signature;
              src = NormalFun;
              body =
                (match d.body with
                | StructuredBody body ->
                    StructuredBody (Charon.Substitute.expr_body_substitute subst body)
                | b -> b);
            }
          in
          Hashtbl.add specialized key (id, List.length !new_regions);
          new_decls := (d.def_id, decl) :: !new_decls;
          (id, List.length !new_regions)
    in
    let visitor =
      object
        inherit [_] map_crate as super

        method! visit_fn_ptr env (fn : fn_ptr) =
          let fn = super#visit_fn_ptr env fn in
          (* A method call through a trait implementation is a call to the
             implementation's method, whose parameters come after the impl's *)
          let fn =
            match fn.kind with
            | TraitMethod ({ kind = TraitImpl impl_ref; _ }, method_id) -> (
                match TraitImplId.Map.find_opt impl_ref.id crate.trait_impls with
                | None -> fn
                | Some impl -> (
                    match TraitMethodId.Map.find_opt method_id impl.methods with
                    | None -> fn
                    | Some m -> (
                        let ig = impl_ref.generics and mg = fn.generics in
                        let generics =
                          {
                            regions = ig.regions @ mg.regions;
                            types = ig.types @ mg.types;
                            const_generics = ig.const_generics @ mg.const_generics;
                            trait_refs = ig.trait_refs @ mg.trait_refs;
                          }
                        in
                        match FunDeclId.Map.find_opt m.binder_value.id crate.fun_decls with
                        | Some d
                          when to_specialize d generics
                               && List.for_all closed generics.types ->
                            { kind = Fun d.def_id; generics }
                        | _ -> fn)))
            | _ -> fn
          in
          match fn.kind with
          | Fun fid -> (
              match FunDeclId.Map.find_opt fid crate.fun_decls with
              | Some d
                when to_specialize d fn.generics && List.for_all closed fn.generics.types ->
                  let id, n = specialize d fn.generics in
                  {
                    kind = Fun id;
                    generics =
                      {
                        regions = fn.generics.regions @ List.init n (fun _ -> RErased);
                        types = [];
                        const_generics = [];
                        trait_refs = [];
                      };
                  }
              | _ -> fn)
          | _ -> fn
      end
    in
    let crate = visitor#visit_crate () crate in
    let fun_decls =
      FunDeclId.Map.of_list
        (FunDeclId.Map.bindings crate.fun_decls
        @ List.map (fun (_, (d : fun_decl)) -> (d.def_id, d)) !new_decls)
    in
    (* Each new function goes right after the group of the original *)
    let declarations =
      Option.map
        (List.concat_map (fun (g : declaration_group) ->
             match g with
             | FunGroup (NonRecGroup id) ->
                 g
                 :: List.filter_map
                      (fun (orig, (d : fun_decl)) ->
                        if orig = id then Some (FunGroup (NonRecGroup d.def_id)) else None)
                      !new_decls
             | _ -> [ g ]))
        crate.declarations
    in
    { crate with fun_decls; declarations }

(** Order the declaration groups so that every item comes after the items it
    refers to, keeping the original order otherwise (witness fork). The
    specializations are placed after the group of the original function, but a
    copy of a body may refer to items declared later (the methods of a closure
    it is instantiated with). The back references (a method to its
    implementation, a closure type to its methods) are not dependencies. *)
let reorder_declarations (crate : crate) : crate =
  match crate.declarations with
  | None -> crate
  | Some groups ->
      let groups = Array.of_list groups in
      let n = Array.length groups in
      let ids : type a. (a -> item_id) -> a g_declaration_group -> item_id list =
       fun to_id g ->
        match g with
        | NonRecGroup id -> [ to_id id ]
        | RecGroup l -> List.map to_id l
      in
      let group_ids (g : declaration_group) : item_id list =
        match g with
        | TypeGroup g -> ids (fun id -> IdType id) g
        | FunGroup g -> ids (fun id -> IdFun id) g
        | GlobalGroup g -> ids (fun id -> IdGlobal id) g
        | TraitDeclGroup g -> ids (fun id -> IdTraitDecl id) g
        | TraitImplGroup g -> ids (fun id -> IdTraitImpl id) g
        | MixedGroup g -> ids (fun id -> id) g
      in
      let group_of : (item_id, int) Hashtbl.t = Hashtbl.create 1024 in
      Array.iteri (fun i g -> List.iter (fun id -> Hashtbl.replace group_of id i) (group_ids g)) groups;
      let refs = ref [] in
      let collector =
        object
          inherit [_] iter_crate
          method! visit_type_decl_id _ id = refs := IdType id :: !refs
          method! visit_fun_decl_id _ id = refs := IdFun id :: !refs
          method! visit_global_decl_id _ id = refs := IdGlobal id :: !refs
          method! visit_trait_decl_id _ id = refs := IdTraitDecl id :: !refs
          method! visit_trait_impl_id _ id = refs := IdTraitImpl id :: !refs
        end
      in
      let item_refs (id : item_id) : item_id list =
        refs := [];
        (match id with
        | IdType id ->
            Option.iter
              (fun (d : type_decl) -> collector#visit_type_decl () { d with src = NormalType })
              (TypeDeclId.Map.find_opt id crate.type_decls)
        | IdFun id ->
            Option.iter
              (fun (d : fun_decl) -> collector#visit_fun_decl () { d with src = NormalFun })
              (FunDeclId.Map.find_opt id crate.fun_decls)
        | IdGlobal id ->
            Option.iter (collector#visit_global_decl ()) (GlobalDeclId.Map.find_opt id crate.global_decls)
        | IdTraitDecl id ->
            Option.iter (collector#visit_trait_decl ()) (TraitDeclId.Map.find_opt id crate.trait_decls)
        | IdTraitImpl id ->
            Option.iter (collector#visit_trait_impl ()) (TraitImplId.Map.find_opt id crate.trait_impls));
        !refs
      in
      let deps =
        Array.mapi
          (fun i g ->
            List.sort_uniq compare
              (List.filter_map
                 (fun r ->
                   match Hashtbl.find_opt group_of r with
                   | Some j when j <> i -> Some j
                   | _ -> None)
                 (List.concat_map item_refs (group_ids g))))
          groups
      in
      let emitted = Array.make n false in
      let out = ref [] in
      let count = ref 0 in
      while !count < n do
        let ready i = (not emitted.(i)) && List.for_all (fun j -> emitted.(j)) deps.(i) in
        let rec first i = if i >= n then None else if ready i then Some i else first (i + 1) in
        let i =
          match first 0 with
          | Some i -> i
          | None ->
              (* A cycle: keep the original order *)
              let rec first_left i = if emitted.(i) then first_left (i + 1) else i in
              first_left 0
        in
        emitted.(i) <- true;
        incr count;
        out := groups.(i) :: !out
      done;
      { crate with declarations = Some (List.rev !out) }

(** Specialize the generic functions given with {!Config.monomorphized_patterns}
    (copies of their bodies, until no call to them with concrete types is left),
    then the opaque ones (see {!specialize_functions_with}). *)
let specialize_opaque_functions (crate : crate) : crate =
  Hashtbl.reset specialized_cache;
  Hashtbl.reset specialized_names;
  let rec mono crate n =
    let crate' = specialize_functions_with ~mono:true crate in
    if n = 0 || FunDeclId.Map.cardinal crate'.fun_decls = FunDeclId.Map.cardinal crate.fun_decls
    then crate'
    else mono crate' (n - 1)
  in
  let crate = mono crate 8 in
  (* A function of the library Aeneas maps to its own definition keeps its
     definition: the body Charon translated (with [--include], for its
     specializations) is dropped *)
  let crate =
    if !Config.monomorphized_mut_patterns = [] then crate
    else
      let ctx = Charon.NameMatcher.ctx_from_crate crate in
      let funs = ExtractBuiltin.builtin_funs_map () in
      {
        crate with
        fun_decls =
          FunDeclId.Map.map
            (fun (d : fun_decl) ->
              match d.body with
              | StructuredBody _ when ExtractBuiltin.NameMatcherMap.mem ctx d.item_meta.name funs ->
                  { d with body = OpaqueBody }
              | _ -> d)
            crate.fun_decls;
      }
  in
  let crate = specialize_functions_with ~mono:false crate in
  if
    !Config.monomorphized_patterns = []
    && !Config.monomorphized_mut_patterns = []
    && !Config.specialized_mut_patterns = []
  then crate
  else reorder_declarations crate

(** Turn the calls to trait methods that resolve to a stateful function into
    direct calls to that function.

    The translation treats a call through a trait as stateless: the trait's
    methods have one signature, in [Result], for every implementation. When the
    implementation is known and its method is stateful (for instance
    [ReadableAccount::lamports] on a view into the accounts), the call must
    take and return the state, so we call the method directly. *)
let devirtualize_stateful_trait_calls (crate : crate) : crate =
  if !Config.stateful_patterns = [] && !Config.stateful_trait_patterns = [] then
    crate
  else
    let is_stateful = fun_is_stateful crate in
    (* A closure's methods are called directly too: then the implementations
       whose methods give back the closure's state (which the traits'
       signatures do not) are no longer referred to *)
    let closure_impl (impl : trait_impl) =
      !Config.monomorphized_mut_patterns <> []
      &&
      match impl.impl_trait.generics.types with
      | TAdt { id; builtin = None; _ } :: _ -> (
          match TypeDeclId.Map.find_opt id crate.type_decls with
          | Some { src = ClosureType _; _ } -> true
          | _ -> false)
      | _ -> false
    in
    let resolve (fn : fn_ptr) : fn_ptr option =
      match fn.kind with
      | TraitMethod ({ kind = TraitImpl impl_ref; _ }, method_id) -> (
          match TraitImplId.Map.find_opt impl_ref.id crate.trait_impls with
          | None -> None
          | Some impl -> (
              match TraitMethodId.Map.find_opt method_id impl.methods with
              | None -> None
              | Some m -> (
                  match FunDeclId.Map.find_opt m.binder_value.id crate.fun_decls with
                  | Some d when is_stateful d || closure_impl impl ->
                      (* The method's parameters come after the impl's *)
                      let ig = impl_ref.generics and mg = fn.generics in
                      Some
                        {
                          kind = Fun d.def_id;
                          generics =
                            {
                              regions = ig.regions @ mg.regions;
                              types = ig.types @ mg.types;
                              const_generics = ig.const_generics @ mg.const_generics;
                              trait_refs = ig.trait_refs @ mg.trait_refs;
                            };
                        }
                  | _ -> None)))
      | _ -> None
    in
    let visitor =
      object
        inherit [_] map_crate as super

        method! visit_fn_operand env (f : fn_operand) =
          match f with
          | FnOpRegular fn -> (
              match resolve fn with
              | Some fn -> FnOpRegular fn
              | None -> super#visit_fn_operand env f)
          | _ -> super#visit_fn_operand env f
      end
    in
    visitor#visit_crate () crate

(** Turn the drops of state handles, and of the values that hold one, into
    calls to their drop glue.

    Dropping a state handle (see {!Config.stateful_type_patterns}) has an
    effect on the state: for a borrowed account, it ends the borrow, after
    which the account can be borrowed again. A value that holds a handle (a
    structure with a handle field) is dropped by its drop glue, which drops the
    handle. We therefore translate the drop
    [drop p], and the call [core::mem::drop(p)], as a call [drop_glue(&mut p)]
    to the drop glue of the handle's type. The drop glue is opaque, and must be
    marked as stateful (see {!Config.stateful_patterns}): the model of the state
    defines what it does.

    This requires precise drops (Charon's [--precise-drops]): a conditional
    drop may or may not run, so it is refused. *)
let state_handle_drops_to_calls
    (glues : (fun_decl_id, type_decl_id) Hashtbl.t) (crate : crate)
    (f : fun_decl) : fun_decl =
  if !Config.stateful_type_patterns = [] then f
  else
    let match_name = ExtractName.match_name crate in
    let handle_pats =
      List.map NameMatcher.parse_pattern !Config.stateful_type_patterns
    in
    let mem_drop_pat = NameMatcher.parse_pattern "core::mem::drop" in
    (* Whether a type holds a handle by value: dropping it drops the handle. A
       borrowed account, for instance, holds the handle to its storage. *)
    let visited = Hashtbl.create 16 in
    let rec is_handle_ty (ty : ty) : bool =
      match ty with
      | TAdt { id; generics; _ } -> (
          List.exists is_handle_ty generics.types
          ||
          match TypeDeclId.Map.find_opt id crate.type_decls with
          | Some d -> (
              List.exists (fun p -> match_name p d.item_meta.name) handle_pats
              ||
              match Hashtbl.find_opt visited id with
              | Some b -> b
              | None -> (
                  Hashtbl.add visited id false;
                  let fields =
                    match d.kind with
                    | Struct fields | Union fields -> fields
                    | Enum variants ->
                        List.concat_map (fun (v : variant) -> v.fields) variants
                    | _ -> []
                  in
                  let b =
                    List.exists (fun (f : field) -> is_handle_ty f.field_ty) fields
                  in
                  Hashtbl.replace visited id b;
                  b))
          | None -> false)
      | TArray (t, _, _) -> is_handle_ty t
      | _ -> false
    in
    (* The drop glue of a handle type, from the [Destruct] proof given to
       [core::mem::drop]. *)
    let drop_glue_of_trait_ref (span : Meta.span) (tr : trait_ref) : fn_ptr =
      match tr.kind with
      | TraitImpl impl_ref -> (
          match TraitImplId.Map.find_opt impl_ref.id crate.trait_impls with
          | Some impl -> (
              (* [Destruct] has a single method, [drop_glue] *)
              let glue =
                match TraitMethodId.Map.bindings impl.methods with
                | [ m ] -> Some m
                | _ -> None
              in
              match glue with
              | Some (_, m) -> (
                  (* Instantiate the glue in the body: its region parameters
                     are erased, like every region in a body. *)
                  match FunDeclId.Map.find_opt m.binder_value.id crate.fun_decls with
                  | Some d
                    when d.generics.types = [] && d.generics.const_generics = []
                         && d.generics.trait_clauses = [] ->
                      {
                        kind = Fun m.binder_value.id;
                        generics =
                          {
                            regions = List.map (fun _ -> RErased) d.generics.regions;
                            types = [];
                            const_generics = [];
                            trait_refs = [];
                          };
                      }
                  | _ ->
                      [%craise] span
                        "The drop glue of a state handle must have no type \
                         parameters")
              | None ->
                  [%craise] span
                    ("Could not find the drop glue of a state handle in the \
                      implementation; its methods: "
                    ^ String.concat ", "
                        (List.map
                           (fun (_, (m : fun_decl_ref binder)) ->
                             match
                               FunDeclId.Map.find_opt m.binder_value.id
                                 crate.fun_decls
                             with
                             | Some d -> Print.name_to_string (Print.crate_to_fmt_env crate) d.item_meta.name
                             | None -> "<missing " ^ FunDeclId.to_string m.binder_value.id ^ ">")
                           (TraitMethodId.Map.bindings impl.methods))))
          | None ->
              [%craise] span
                "Could not find the implementation of [Destruct] for a state \
                 handle")
      | _ ->
          [%craise] span
            "The drop glue of a state handle must come from a known \
             implementation of [Destruct]"
    in
    match f.body with
    | StructuredBody body ->
        let new_locals = ref [] in
        let _, gen =
          LocalId.mk_stateful_generator_starting_at_id
            (LocalId.of_int (List.length body.locals.locals))
        in
        let fresh_local ty =
          let local =
            {
              index = gen ();
              local_ty = TypesUtils.ty_erase_regions ty;
              name = None;
              span = f.item_meta.span;
              is_mutable = true;
              borrowck_constraints = [];
              drop_flag_for = None;
            }
          in
          new_locals := local :: !new_locals;
          local.index
        in
        let mk_st span kind =
          { span; statement_id = StatementId.zero; kind; comments_before = [] }
        in
        (* [drop_glue(&mut p)] *)
        let call_glue (span : Meta.span) (glue : fn_ptr) (p : place) :
            statement list =
          (match (glue.kind, p.ty) with
          | Fun fid, TAdt { id; _ } -> Hashtbl.replace glues fid id
          | _ ->
              [%craise] span
                "The drop glue of a state handle must be a known function");
          let ref_ty = TRef (RErased, p.ty, RMut) in
          let r = fresh_local ref_ty in
          let unit = fresh_local mk_unit_ty in
          [
            mk_st span
              (Assign
                 ( { kind = PlaceLocal r; ty = ref_ty },
                   RvRef (p, BMut, Constant mk_unit_const) ));
            mk_st span
              (Call
                 ( {
                     func = FnOpRegular glue;
                     args = [ Move { kind = PlaceLocal r; ty = ref_ty } ];
                     safety = Inherit;
                   },
                   { kind = PlaceLocal unit; ty = mk_unit_ty },
                   { span; block_id = BlockId.zero; statements = [] } ));
          ]
        in
        let update (st : statement) : statement list =
          match st.kind with
          | Drop (p, glue, kind, _) when is_handle_ty p.ty -> (
              match kind with
              | Precise -> call_glue st.span glue p
              | Conditional ->
                  [%craise] st.span
                    "Conditional drop of a state handle: run Charon with \
                     --precise-drops")
          | Call ({ func = FnOpRegular { kind = Fun fid; generics }; args; _ }, _, _)
            -> (
              match (FunDeclId.Map.find_opt fid crate.fun_decls, args) with
              | Some d, [ Move p ]
                when match_name mem_drop_pat d.item_meta.name && is_handle_ty p.ty
                -> (
                  match generics.trait_refs with
                  | tr :: _ ->
                      call_glue st.span
                        (drop_glue_of_trait_ref st.span tr.binder_value)
                        p
                  | [] ->
                      [%craise] st.span
                        "core::mem::drop of a state handle without a [Destruct] \
                         proof: run Charon with --precise-drops")
              | _ -> [ st ])
          | _ -> [ st ]
        in
        let body_body = map_statement update body.body in
        {
          f with
          body =
            StructuredBody
              {
                body with
                body = body_body;
                locals =
                  {
                    body.locals with
                    locals = body.locals.locals @ List.rev !new_locals;
                  };
              };
        }
    | _ -> f

(** Apply {!state_handle_drops_to_calls} to every function, then make the drop
    glues it calls ordinary functions named [<handle type>::drop]: as methods of
    the [Destruct] implementations, they would be removed with the marker trait
    [Destruct] (see {!filter_marker_traits}). *)
let state_handle_drops (crate : crate) : crate =
  let glues = Hashtbl.create 4 in
  let fun_decls =
    FunDeclId.Map.map (state_handle_drops_to_calls glues crate) crate.fun_decls
  in
  let fun_decls =
    FunDeclId.Map.map
      (fun (d : fun_decl) ->
        match Hashtbl.find_opt glues d.def_id with
        | None -> d
        | Some ty_id ->
            let ty = TypeDeclId.Map.find ty_id crate.type_decls in
            let name =
              ty.item_meta.name @ [ PeIdent ("drop", Disambiguator.zero) ]
            in
            { d with src = NormalFun; item_meta = { d.item_meta with name } })
      fun_decls
  in
  { crate with fun_decls }

(** Turn the mutable references to state handles into shared references.

    A state handle (see {!Config.stateful_type_patterns}) is an index into the
    state the translation threads explicitly: what a mutable reference to a
    handle allows, updating the data behind it, goes through the stateful
    functions, which update the state. Keeping the mutable reference would make
    the translation give the handle back from every call, and would make the
    structures holding such a reference contain mutable borrows.

    This is only sound if the code never changes a handle itself through the
    reference. Writing through it is rejected by the symbolic interpreter once
    the reference is shared; giving it to a function is only allowed if the
    function is translated (so the same rule applies to its body) or marked as
    stateful. Any other call, for instance [core::mem::swap], is refused. *)
let state_handle_refs_to_shared (crate : crate) : crate =
  if !Config.stateful_type_patterns = [] then crate
  else
    let match_name = ExtractName.match_name crate in
    let handle_pats =
      List.map NameMatcher.parse_pattern !Config.stateful_type_patterns
    in
    let is_handle_ty (ty : ty) : bool =
      match ty with
      | TAdt { id; _ } -> (
          match TypeDeclId.Map.find_opt id crate.type_decls with
          | Some d ->
              List.exists (fun p -> match_name p d.item_meta.name) handle_pats
          | None -> false)
      | _ -> false
    in
    let is_mut_handle_ref (ty : ty) : bool =
      match ty with
      | TRef (_, inner, RMut) -> is_handle_ty inner
      | _ -> false
    in
    (* A handle may have fields the code reads (see {!prune_struct_fields});
       it must not write them, since its updates go through the state. *)
    let rec writes_handle_field (p : place) : bool =
      match p.kind with
      | PlaceProjection (sub, Field _) -> is_handle_ty sub.ty || writes_handle_field sub
      | PlaceProjection (sub, _) -> writes_handle_field sub
      | _ -> false
    in
    (* Check the calls *)
    let checker =
      object
        inherit [_] iter_crate_with_span as super

        method! visit_statement span (st : statement) =
          (match st.kind with
          | Assign (p, _) when writes_handle_field p ->
              [%craise] st.span
                "The code writes a field of a state handle: its updates must go \
                 through the stateful functions"
          | _ -> ());
          (match st.kind with
          | Call (({ func; args; _ } as call), _, _) ->
              let gives_mut_handle =
                List.exists
                  (fun (op : operand) ->
                    match op with
                    | Copy (p, _) | Read p | Move p -> is_mut_handle_ref p.ty
                    | Constant _ -> false)
                  args
              in
              let allowed =
                match func with
                | FnOpRegular { kind = Fun fid; _ } -> (
                    match FunDeclId.Map.find_opt fid crate.fun_decls with
                    | Some d -> (
                        match d.body with
                        | StructuredBody _ -> true
                        | _ ->
                            fun_is_stateful crate d
                            || List.exists
                                 (fun p ->
                                   match_name (NameMatcher.parse_pattern p)
                                     d.item_meta.name)
                                 !Config.pure_on_handles_patterns)
                    | None -> false)
                | _ -> false
              in
              if gives_mut_handle && not allowed then
                let pattern =
                  match func with
                  | FnOpRegular { kind = Fun fid; _ } -> (
                      match FunDeclId.Map.find_opt fid crate.fun_decls with
                      | Some d ->
                          let mctx = Charon.NameMatcher.ctx_from_crate crate in
                          let c : Charon.NameMatcher.to_pat_config =
                            {
                              tgt = TkPattern;
                              use_trait_decl_refs =
                                ExtractName.match_with_trait_decl_refs;
                            }
                          in
                          let pat =
                            LlbcAstUtils.name_to_pattern (Some st.span) mctx c
                              d.item_meta.name
                          in
                          "\nName pattern: '"
                          ^ Charon.NameMatcher.pattern_to_string
                              { tgt = TkPattern } pat
                          ^ "'"
                      | None -> "")
                  | _ -> ""
                in
                [%craise] st.span
                  ("A mutable reference to a state handle is given to a \
                    function which is neither translated nor stateful: "
                  ^ call_to_string crate call ^ pattern)
          | _ -> ());
          super#visit_statement span st
      end
    in
    checker#visit_crate None crate;
    let visitor =
      object
        inherit [_] map_crate as super

        method! visit_ty env (ty : ty) =
          let ty = super#visit_ty env ty in
          match ty with
          | TRef (r, inner, RMut) when is_handle_ty inner ->
              TRef (r, inner, RShared)
          | _ -> ty

        method! visit_rvalue env (rv : rvalue) =
          let rv = super#visit_rvalue env rv in
          match rv with
          | RvRef (p, (BMut | BTwoPhaseMut), meta) when is_handle_ty p.ty ->
              RvRef (p, BShared, meta)
          | _ -> rv
      end
    in
    visitor#visit_crate () crate

(** Translate the shared references to sized types as values (see
    {!Config.shared_refs_as_values}).

    The bodies are rewritten first, while the places still have their original
    types: [&p] becomes a read of [p], [*r] becomes [r], and copying a reference
    becomes reading its value. Then every type [&T] becomes [T].

    Refused if interior mutability other than a state handle is reachable behind
    an erased reference, or if a raw pointer is taken from one. Slices, arrays,
    strings, trait objects, type variables and associated types keep their
    references (see {!Substitute.shared_ref_pointee_is_erasable}); those of
    type variables are erased when the variables are instantiated. *)
let shared_refs_to_values (crate : crate) : crate =
  if not !Config.shared_refs_as_values then crate
  else
    let match_name = ExtractName.match_name crate in
    let handle_pats =
      List.map NameMatcher.parse_pattern !Config.stateful_type_patterns
    in
    let cell_pats =
      List.map NameMatcher.parse_pattern
        [
          "core::cell::Cell";
          "core::cell::RefCell";
          "core::cell::UnsafeCell";
          "core::cell::OnceCell";
          "core::cell::LazyCell";
          "std::sync::Mutex";
          "std::sync::RwLock";
        ]
    in
    let decl_matches pats (id : type_decl_id) =
      match TypeDeclId.Map.find_opt id crate.type_decls with
      | Some d -> List.exists (fun p -> match_name p d.item_meta.name) pats
      | None -> false
    in
    let erasable = Substitute.shared_ref_pointee_is_erasable in
    let is_erased_ref (ty : ty) : bool =
      match ty with
      | TRef (_, inner, RShared) -> erasable inner
      | _ -> false
    in
    (* Interior mutability reachable behind a type, state handles excepted *)
    let visited = Hashtbl.create 64 in
    let rec has_interior_mut (ty : ty) : bool =
      match ty with
      | TAdt { id; generics; builtin = None } ->
          if decl_matches handle_pats id then false
          else if decl_matches cell_pats id then true
          else
            List.exists has_interior_mut generics.types
            ||
            if Hashtbl.mem visited id then false
            else (
              Hashtbl.add visited id ();
              match TypeDeclId.Map.find_opt id crate.type_decls with
              | Some { kind = Struct fields | Union fields; _ } ->
                  List.exists (fun (f : field) -> has_interior_mut f.field_ty) fields
              | Some { kind = Enum variants; _ } ->
                  List.exists
                    (fun (v : variant) ->
                      List.exists
                        (fun (f : field) -> has_interior_mut f.field_ty)
                        v.fields)
                    variants
              | _ -> false)
      | TAdt { generics; _ } -> List.exists has_interior_mut generics.types
      | TArray (t, _, _) | TSlice (t, _) | TRef (_, t, _) -> has_interior_mut t
      | _ -> false
    in
    let check_erasable (span : Meta.span) (ty : ty) =
      match ty with
      | TRef (_, inner, RShared) when erasable inner ->
          if has_interior_mut inner then
            [%craise] span
              "A shared reference to a value with interior mutability other \
               than a state handle cannot be translated as a value"
      | _ -> ()
    in
    (* Rewrite the bodies, with the original types *)
    (* A shared reference to a mutable reference only gives read access to
       the value behind both: [& &mut T] is translated as [T], and [**r] as [r]. *)
    let is_shared_to_mut (ty : ty) : bool =
      match ty with
      | TRef (_, TRef (_, inner, RMut), RShared) -> erasable inner
      | _ -> false
    in
    let rec rw_place (p : place) : place =
      match p.kind with
      | PlaceProjection ({ kind = PlaceProjection (q, Deref); _ }, Deref)
        when is_shared_to_mut q.ty ->
          rw_place q
      | PlaceProjection (sub, Deref) when is_erased_ref sub.ty -> rw_place sub
      | PlaceProjection (sub, e) -> { p with kind = PlaceProjection (rw_place sub, e) }
      | _ -> p
    in
    let body_visitor =
      object
        inherit [_] map_statement as super

        method! visit_statement _ st = super#visit_statement st.span st

        method! visit_place _ p = rw_place p

        method! visit_operand span op =
          match op with
          | Copy (p, _) when is_erased_ref p.ty ->
              check_erasable span p.ty;
              Read (rw_place p)
          | _ -> super#visit_operand span op

        method! visit_rvalue span rv =
          match rv with
          | RvRef (p, (BShared | BShallow), _)
            when (match p.ty with
                 | TRef (_, inner, RMut) -> erasable inner
                 | _ -> false) ->
              (* [&r] with [r : &mut T]: read the value behind [r] *)
              let inner =
                match p.ty with TRef (_, inner, _) -> inner | _ -> p.ty
              in
              check_erasable span (TRef (RErased, inner, RShared));
              Use
                ( Read (rw_place { kind = PlaceProjection (p, Deref); ty = inner }),
                  NoRetag )
          | RvRef (p, (BShared | BShallow), _) when erasable p.ty ->
              check_erasable span (TRef (RErased, p.ty, RShared));
              Use (Read (rw_place p), NoRetag)
          | RawPtr (p, _, _) when is_erased_ref p.ty ->
              [%craise] span
                "A raw pointer is taken from a shared reference translated as \
                 a value"
          | _ -> super#visit_rvalue span rv
      end
    in
    let fun_decls =
      FunDeclId.Map.map
        (fun (d : fun_decl) ->
          match d.body with
          | StructuredBody body ->
              let body' = body_visitor#visit_block d.item_meta.span body.body in
              { d with body = StructuredBody { body with body = body' } }
          | _ -> d)
        crate.fun_decls
    in
    let crate = { crate with fun_decls } in
    (* Then the types *)
    let type_visitor =
      object
        inherit [_] map_crate as super

        method! visit_ty env ty =
          Substitute.erase_shared_refs (super#visit_ty env ty)
      end
    in
    type_visitor#visit_crate () crate

(** Remove the lifetime parameters of structures and enumerations that none of
    their fields uses any more.

    Translating shared references as values (see {!shared_refs_to_values})
    leaves structures like [BorrowedInstructionAccount<'a, 'b>] whose fields no
    longer mention ['a] or ['b]. The interpreter would still project borrows
    over these regions, though nothing is behind them. We remove such
    parameters from the declarations and from every use of the types, until
    nothing changes (removing them from one type can free those of another). *)
let remove_unused_region_params (crate : crate) : crate =
  if not !Config.shared_refs_as_values then crate
  else
    let free_regions_in_ty (ty : ty) : RegionId.Set.t =
      let acc = ref RegionId.Set.empty in
      let v =
        object
          inherit [_] iter_ty
          method! visit_RVar _ var =
            match var with
            | Free id -> acc := RegionId.Set.add id !acc
            | Bound _ -> ()
        end
      in
      v#visit_ty () ty;
      !acc
    in
    let fields_of (d : type_decl) : field list option =
      match d.kind with
      | Struct fields | Union fields -> Some fields
      | Enum variants -> Some (List.concat_map (fun (v : variant) -> v.fields) variants)
      | _ -> None
    in
    let value_pats = List.map NameMatcher.parse_pattern !Config.value_type_patterns in
    let is_value_type (d : type_decl) : bool =
      List.exists
        (fun p -> try ExtractName.match_name crate p d.item_meta.name with Not_found -> false)
        value_pats
    in
    let rec loop (crate : crate) : crate =
      (* For each type, the indices of the region parameters to keep *)
      let kept : (type_decl_id, RegionId.id list) Hashtbl.t = Hashtbl.create 16 in
      TypeDeclId.Map.iter
        (fun id (d : type_decl) ->
          match fields_of d with
          | Some fields when d.generics.regions <> [] ->
              let used =
                List.fold_left
                  (fun acc (f : field) -> RegionId.Set.union acc (free_regions_in_ty f.field_ty))
                  RegionId.Set.empty fields
              in
              let params = List.map (fun (r : region_param) -> r.index) d.generics.regions in
              let keep = List.filter (fun r -> RegionId.Set.mem r used) params in
              if List.length keep < List.length params then Hashtbl.add kept id keep
          | None when d.generics.regions <> [] && is_value_type d -> Hashtbl.add kept id []
          | _ -> ())
        crate.type_decls;
      if Hashtbl.length kept = 0 then crate
      else
        (* Every use of these types drops the arguments of the removed params *)
        let keep_args (id : type_decl_id) (regions : region list) : region list =
          match Hashtbl.find_opt kept id with
          | None -> regions
          | Some keep ->
              let d = TypeDeclId.Map.find id crate.type_decls in
              List.filteri
                (fun i _ ->
                  let r = (List.nth d.generics.regions i).index in
                  List.mem r keep)
                regions
        in
        let refs =
          object
            inherit [_] map_crate as super

            method! visit_type_decl_ref env (r : type_decl_ref) =
              let r = super#visit_type_decl_ref env r in
              { r with generics = { r.generics with regions = keep_args r.id r.generics.regions } }
          end
        in
        let crate = refs#visit_crate () crate in
        (* The declarations lose the parameters, and the kept ones are renumbered *)
        let type_decls =
          TypeDeclId.Map.map
            (fun (d : type_decl) ->
              match Hashtbl.find_opt kept d.def_id with
              | None -> d
              | Some keep ->
                  let renumber =
                    List.mapi (fun i r -> (r, RegionId.of_int i)) keep
                  in
                  let rename id = List.assoc id renumber in
                  let regions =
                    List.filter_map
                      (fun (r : region_param) ->
                        if List.mem r.index keep then Some { r with index = rename r.index }
                        else None)
                      d.generics.regions
                  in
                  let mentions_removed (r : region) =
                    match r with
                    | RVar (Free id) -> not (List.mem id keep)
                    | _ -> false
                  in
                  let outlives =
                    List.filter
                      (fun (p : outlives_pred region_binder) ->
                        let a, b = p.binder_value in
                        not (mentions_removed a || mentions_removed b))
                      d.generics.outlives
                  in
                  let v =
                    object
                      inherit [_] map_type_decl
                      method! visit_RVar _ var =
                        match var with
                        | Free id when List.mem id keep -> RVar (Free (rename id))
                        | _ -> RVar var
                    end
                  in
                  let d = v#visit_type_decl () d in
                  { d with generics = { d.generics with regions; outlives } })
            crate.type_decls
        in
        loop { crate with type_decls }
    in
    loop crate

(** Keep only the fields the code reads in the structures given with
    {!Config.pruned_struct_patterns}.

    Such a structure is typically a context the runtime hands to the code under
    translation: the code reads a few of its fields, and the others may have
    types the translation cannot handle (mutable borrows, trait objects). Since
    the translated code never builds the structure, a field it never reads
    cannot influence it, and the structure is translated with the fields it
    reads, renumbered. Building such a structure is refused. *)
let prune_struct_fields (crate : crate) : crate =
  if !Config.pruned_struct_patterns = [] then crate
  else
    let match_name = ExtractName.match_name crate in
    let pats =
      List.map NameMatcher.parse_pattern !Config.pruned_struct_patterns
    in
    let pruned =
      TypeDeclId.Map.filter
        (fun _ (d : type_decl) ->
          match d.kind with
          | Struct _ ->
              List.exists (fun p -> match_name p d.item_meta.name) pats
          | _ -> false)
        crate.type_decls
    in
    let pruned_id (ty : ty) : type_decl_id option =
      match ty with
      | TAdt { id; _ } when TypeDeclId.Map.mem id pruned -> Some id
      | _ -> None
    in
    (* The drop glue of a pruned structure drops every field: it does not read
       them in the sense that matters here, and cannot be kept once they are
       removed. The code never drops such a structure (it does not build any),
       so its drop glue becomes opaque. *)
    let destruct_pat = NameMatcher.parse_pattern "core::marker::Destruct" in
    let is_pruned_drop_glue (d : fun_decl) : bool =
      match (d.src, d.signature.inputs) with
      | TraitImplFun (_, trait_ref, _, _), [ TRef (_, ty, _) ] -> (
          (* The reference may already be shared, for a state handle *)
          Option.is_some (pruned_id ty)
          &&
          match TraitDeclId.Map.find_opt trait_ref.id crate.trait_decls with
          | Some t -> match_name destruct_pat t.item_meta.name
          | None -> false)
      | NormalFun, [ TRef (_, (TAdt { id; _ } as ty), _) ] ->
          (* The drop glue of a state handle, made an ordinary function named
             [<handle>::drop] (see [state_handle_drops]) *)
          Option.is_some (pruned_id ty)
          && d.item_meta.name
             = (TypeDeclId.Map.find id crate.type_decls).item_meta.name
               @ [ PeIdent ("drop", Disambiguator.zero) ]
      | _ -> false
    in
    if Sys.getenv_opt "AENEAS_DEBUG_PRUNE" <> None then
      FunDeclId.Map.iter
        (fun _ (d : fun_decl) ->
          match d.signature.inputs with
          | [ TRef (_, ty, _) ] when Option.is_some (pruned_id ty) ->
              let fmt_env = Print.crate_to_fmt_env crate in
              prerr_endline
                ("prune: " ^ Print.name_to_string fmt_env d.item_meta.name
                ^ " src="
                ^ (match d.src with
                  | TraitImplFun _ -> "impl"
                  | NormalFun -> "normal"
                  | _ -> "other")
                ^ " glue=" ^ string_of_bool (is_pruned_drop_glue d))
          | _ -> ())
        crate.fun_decls;
    let crate =
      {
        crate with
        fun_decls =
          FunDeclId.Map.map
            (fun (d : fun_decl) ->
              if is_pruned_drop_glue d then { d with body = OpaqueBody } else d)
            crate.fun_decls;
      }
    in
    (* The fields read, by structure *)
    let used : (type_decl_id, FieldId.Set.t) Hashtbl.t = Hashtbl.create 4 in
    let collector =
      object
        inherit [_] iter_crate_with_span as super

        method! visit_place span (p : place) =
          (match p.kind with
          | PlaceProjection (sub, Field (None, fid)) -> (
              match pruned_id sub.ty with
              | Some id ->
                  let s =
                    Option.value ~default:FieldId.Set.empty
                      (Hashtbl.find_opt used id)
                  in
                  Hashtbl.replace used id (FieldId.Set.add fid s)
              | None -> ())
          | _ -> ());
          super#visit_place span p

        method! visit_rvalue span (rv : rvalue) =
          (match rv with
          | Aggregate (AggregatedAdt (r, _, _), _)
            when TypeDeclId.Map.mem r.id pruned ->
              [%craise_opt_span] (Option.map snd span)
                "Cannot build a structure whose fields are pruned (see \
                 -prune-fields)"
          | _ -> ());
          super#visit_rvalue span rv
      end
    in
    collector#visit_crate None crate;
    (* The new index of each field read *)
    let renumbering : (type_decl_id, field_id FieldId.Map.t) Hashtbl.t =
      Hashtbl.create 4
    in
    TypeDeclId.Map.iter
      (fun id _ ->
        let s =
          Option.value ~default:FieldId.Set.empty (Hashtbl.find_opt used id)
        in
        Hashtbl.add renumbering id
          (FieldId.Map.of_list
             (List.mapi
                (fun i fid -> (fid, FieldId.of_int i))
                (FieldId.Set.elements s))))
      pruned;
    let renumber (id : type_decl_id) (fid : field_id) : field_id =
      FieldId.Map.find fid (Hashtbl.find renumbering id)
    in
    let visitor =
      object
        inherit [_] map_crate as super

        method! visit_place env (p : place) =
          let p = super#visit_place env p in
          match p.kind with
          | PlaceProjection (sub, Field (None, fid)) -> (
              match pruned_id sub.ty with
              | Some id ->
                  {
                    p with
                    kind = PlaceProjection (sub, Field (None, renumber id fid));
                  }
              | None -> p)
          | _ -> p
      end
    in
    let crate = visitor#visit_crate () crate in
    let type_decls =
      TypeDeclId.Map.map
        (fun (d : type_decl) ->
          match (Hashtbl.find_opt renumbering d.def_id, d.kind) with
          | Some m, Struct fields ->
              let fields =
                List.filteri
                  (fun i _ -> FieldId.Map.mem (FieldId.of_int i) m)
                  fields
              in
              (* The layout describes the whole structure (and refers to the
                 types of all its fields): it does not hold any more. *)
              {
                d with
                kind = Struct fields;
                layout = [];
                monomorphic_layouts = [];
              }
          | _ -> d)
        crate.type_decls
    in
    { crate with type_decls }

(** Leave out the items given with {!Config.excluded_patterns}, and the items
    under them, except those given with {!Config.kept_patterns}. An item is
    under a pattern when a prefix of its name matches the pattern.

    A kept item under an excluded one loses, in its name, the last segment of
    the excluded prefix: the name may refer to an excluded implementation, which
    could then not be printed. *)
let exclude_items (crate : crate) : crate =
  if !Config.excluded_patterns = [] then crate
  else
    let match_name = ExtractName.match_name crate in
    let parse = List.map NameMatcher.parse_pattern in
    let excluded_pats = parse !Config.excluded_patterns in
    let kept_pats = parse !Config.kept_patterns in
    let under (pats : NameMatcher.pattern list) (name : name) : bool =
      let prefixes =
        List.init (List.length name) (fun i ->
            List.filteri (fun j _ -> j <= i) name)
      in
      List.exists (fun prefix -> List.exists (fun p -> match_name p prefix) pats) prefixes
    in
    let excluded (name : name) : bool =
      under excluded_pats name && not (under kept_pats name)
    in
    (* The length of the shortest excluded prefix of a name, if any *)
    let excluded_prefix_len (name : name) : int option =
      let n = List.length name in
      let rec find i =
        if i > n then None
        else
          let prefix = List.filteri (fun j _ -> j < i) name in
          if List.exists (fun p -> match_name p prefix) excluded_pats then
            Some i
          else find (i + 1)
      in
      find 1
    in
    let rename (name : name) : name =
      match excluded_prefix_len name with
      | Some i -> List.filteri (fun j _ -> j <> i - 1) name
      | None -> name
    in
    let rename_meta (m : item_meta) : item_meta =
      { m with name = rename m.name }
    in
    let fun_decls =
      FunDeclId.Map.map
        (fun (d : fun_decl) -> { d with item_meta = rename_meta d.item_meta })
        (FunDeclId.Map.filter
           (fun _ (d : fun_decl) -> not (excluded d.item_meta.name))
           crate.fun_decls)
    in
    (* Kept items under an excluded one lose the excluded element of their name
       (whatever their kind: a closure type inside a kept function, say) *)
    let type_decls =
      TypeDeclId.Map.map
        (fun (d : type_decl) -> { d with item_meta = rename_meta d.item_meta })
        (TypeDeclId.Map.filter (fun _ (d : type_decl) -> not (excluded d.item_meta.name)) crate.type_decls)
    in
    let global_decls =
      GlobalDeclId.Map.map
        (fun (d : global_decl) -> { d with item_meta = rename_meta d.item_meta })
        (GlobalDeclId.Map.filter (fun _ (d : global_decl) -> not (excluded d.item_meta.name)) crate.global_decls)
    in
    let trait_decls =
      TraitDeclId.Map.map
        (fun (d : trait_decl) -> { d with item_meta = rename_meta d.item_meta })
        (TraitDeclId.Map.filter (fun _ (d : trait_decl) -> not (excluded d.item_meta.name)) crate.trait_decls)
    in
    let trait_impls =
      TraitImplId.Map.map
        (fun (d : trait_impl) -> { d with item_meta = rename_meta d.item_meta })
        (TraitImplId.Map.filter (fun _ (d : trait_impl) -> not (excluded d.item_meta.name)) crate.trait_impls)
    in
    let kept_id (id : item_id) : bool =
      match id with
      | IdType id -> TypeDeclId.Map.mem id type_decls
      | IdTraitDecl id -> TraitDeclId.Map.mem id trait_decls
      | IdTraitImpl id -> TraitImplId.Map.mem id trait_impls
      | IdFun id -> FunDeclId.Map.mem id fun_decls
      | IdGlobal id -> GlobalDeclId.Map.mem id global_decls
    in
    let filter_group :
          'a.
          ('a -> bool) ->
          ('a g_declaration_group -> declaration_group) ->
          'a g_declaration_group ->
          declaration_group option =
     fun mem mk g ->
      match g with
      | NonRecGroup id -> if mem id then Some (mk g) else None
      | RecGroup ids -> (
          match List.filter mem ids with
          | [] -> None
          | ids -> Some (mk (RecGroup ids)))
    in
    let filter_decl_group (g : declaration_group) : declaration_group option =
      match g with
      | TypeGroup g ->
          filter_group (fun id -> kept_id (IdType id)) (fun g -> TypeGroup g) g
      | FunGroup g -> filter_group (fun id -> kept_id (IdFun id)) (fun g -> FunGroup g) g
      | GlobalGroup g ->
          filter_group (fun id -> kept_id (IdGlobal id)) (fun g -> GlobalGroup g) g
      | TraitDeclGroup g ->
          filter_group (fun id -> kept_id (IdTraitDecl id)) (fun g -> TraitDeclGroup g) g
      | TraitImplGroup g ->
          filter_group (fun id -> kept_id (IdTraitImpl id)) (fun g -> TraitImplGroup g) g
      | MixedGroup g -> filter_group kept_id (fun g -> MixedGroup g) g
    in
    let declarations =
      Option.map (List.filter_map filter_decl_group) crate.declarations
    in
    {
      crate with
      fun_decls;
      type_decls;
      global_decls;
      trait_decls;
      trait_impls;
      declarations;
    }

(** Remove the items the crate under translation does not reach any more.

    Pruning fields (see {!prune_struct_fields}) and excluding items (see
    {!exclude_items}) leave behind declarations only the removed parts used: the
    types of the removed fields, the trait implementations for the pruned
    structures, and so on. They would clutter the output, and the opaque ones
    would need a model. We keep the items reachable from the items of the crate
    itself, following every reference to a type, function, global, trait
    declaration or trait implementation. *)
let remove_unreachable_items (crate : crate) : crate =
  if
    !Config.pruned_struct_patterns = []
    && !Config.excluded_patterns = []
    && !Config.root_patterns = []
  then crate
  else
    let reached : (item_id, unit) Hashtbl.t = Hashtbl.create 256 in
    let parent : (item_id, item_id) Hashtbl.t = Hashtbl.create 256 in
    let current = ref None in
    let worklist = ref [] in
    let reach (id : item_id) =
      if not (Hashtbl.mem reached id) then (
        Hashtbl.add reached id ();
        Option.iter (fun p -> Hashtbl.replace parent id p) !current;
        worklist := id :: !worklist)
    in
    let collector =
      object
        inherit [_] iter_crate

        method! visit_type_decl_id _ id = reach (IdType id)
        method! visit_fun_decl_id _ id = reach (IdFun id)
        method! visit_global_decl_id _ id = reach (IdGlobal id)
        method! visit_trait_decl_id _ id = reach (IdTraitDecl id)
        method! visit_trait_impl_id _ id = reach (IdTraitImpl id)
      end
    in
    let visit_item (id : item_id) =
      match id with
      | IdType id ->
          Option.iter (collector#visit_type_decl ())
            (TypeDeclId.Map.find_opt id crate.type_decls)
      | IdFun id ->
          Option.iter (collector#visit_fun_decl ())
            (FunDeclId.Map.find_opt id crate.fun_decls)
      | IdGlobal id ->
          Option.iter (collector#visit_global_decl ())
            (GlobalDeclId.Map.find_opt id crate.global_decls)
      | IdTraitDecl id ->
          Option.iter (collector#visit_trait_decl ())
            (TraitDeclId.Map.find_opt id crate.trait_decls)
      | IdTraitImpl id ->
          Option.iter (collector#visit_trait_impl ())
            (TraitImplId.Map.find_opt id crate.trait_impls)
    in
    (* The roots: the items of the crate itself, and the functions whose body
       is translated (from crates included with Charon's [--include]) *)
    let root_pats = List.map NameMatcher.parse_pattern !Config.root_patterns in
    let root (m : item_meta) (id : item_id) =
      if root_pats = [] then (if m.is_local then reach id)
      else if
        List.exists
          (fun p -> try ExtractName.match_name crate p m.name with Not_found -> false)
          root_pats
      then reach id
    in
    FunDeclId.Map.iter
      (fun id (d : fun_decl) ->
        match d.body with
        | StructuredBody _ when root_pats = [] -> reach (IdFun id)
        | _ -> root d.item_meta (IdFun id))
      crate.fun_decls;
    TypeDeclId.Map.iter (fun id (d : type_decl) -> root d.item_meta (IdType id)) crate.type_decls;
    GlobalDeclId.Map.iter
      (fun id (d : global_decl) -> root d.item_meta (IdGlobal id))
      crate.global_decls;
    TraitDeclId.Map.iter
      (fun id (d : trait_decl) -> root d.item_meta (IdTraitDecl id))
      crate.trait_decls;
    TraitImplId.Map.iter
      (fun id (d : trait_impl) -> root d.item_meta (IdTraitImpl id))
      crate.trait_impls;
    let rec loop () =
      match !worklist with
      | [] -> ()
      | id :: rest ->
          worklist := rest;
          current := Some id;
          visit_item id;
          loop ()
    in
    loop ();
    (match Sys.getenv_opt "AENEAS_WHY" with
    | None -> ()
    | Some target ->
        let fmt_env = Print.crate_to_fmt_env crate in
        let name_of (id : item_id) =
          match id with
          | IdType id -> (
              match TypeDeclId.Map.find_opt id crate.type_decls with
              | Some d -> Print.name_to_string fmt_env d.item_meta.name
              | None -> "?")
          | IdFun id -> (
              match FunDeclId.Map.find_opt id crate.fun_decls with
              | Some d -> Print.name_to_string fmt_env d.item_meta.name
              | None -> "?")
          | IdGlobal id -> (
              match GlobalDeclId.Map.find_opt id crate.global_decls with
              | Some d -> Print.name_to_string fmt_env d.item_meta.name
              | None -> "?")
          | IdTraitDecl id -> (
              match TraitDeclId.Map.find_opt id crate.trait_decls with
              | Some d -> Print.name_to_string fmt_env d.item_meta.name
              | None -> "?")
          | IdTraitImpl id -> (
              match TraitImplId.Map.find_opt id crate.trait_impls with
              | Some d -> "impl " ^ Print.name_to_string fmt_env d.item_meta.name
              | None -> "?")
        in
        Hashtbl.iter
          (fun id () ->
            if name_of id = target then
              let rec chain id =
                prerr_endline ("  reached from: " ^ name_of id);
                match Hashtbl.find_opt parent id with
                | Some p -> chain p
                | None -> ()
              in
              chain id)
          reached);
    let kept id = Hashtbl.mem reached id in
    (match Sys.getenv_opt "AENEAS_DROPPED" with
    | None -> ()
    | Some sub ->
        let fmt_env = Print.crate_to_fmt_env crate in
        TraitImplId.Map.iter
          (fun id (d : trait_impl) ->
            let n = Print.name_to_string fmt_env d.item_meta.name in
            if (not (kept (IdTraitImpl id)))
               && Str.string_match (Str.regexp (".*" ^ Str.quote sub)) n 0
            then prerr_endline ("dropped impl: " ^ n))
          crate.trait_impls);
    let filter_group :
          'a.
          ('a -> item_id) ->
          ('a g_declaration_group -> declaration_group) ->
          'a g_declaration_group ->
          declaration_group option =
     fun to_id mk g ->
      match g with
      | NonRecGroup id -> if kept (to_id id) then Some (mk g) else None
      | RecGroup ids -> (
          match List.filter (fun id -> kept (to_id id)) ids with
          | [] -> None
          | ids -> Some (mk (RecGroup ids)))
    in
    let filter_decl_group (g : declaration_group) : declaration_group option =
      match g with
      | TypeGroup g -> filter_group (fun id -> IdType id) (fun g -> TypeGroup g) g
      | FunGroup g -> filter_group (fun id -> IdFun id) (fun g -> FunGroup g) g
      | GlobalGroup g ->
          filter_group (fun id -> IdGlobal id) (fun g -> GlobalGroup g) g
      | TraitDeclGroup g ->
          filter_group (fun id -> IdTraitDecl id) (fun g -> TraitDeclGroup g) g
      | TraitImplGroup g ->
          filter_group (fun id -> IdTraitImpl id) (fun g -> TraitImplGroup g) g
      | MixedGroup g -> filter_group (fun id -> id) (fun g -> MixedGroup g) g
    in
    {
      crate with
      type_decls = TypeDeclId.Map.filter (fun id _ -> kept (IdType id)) crate.type_decls;
      fun_decls = FunDeclId.Map.filter (fun id _ -> kept (IdFun id)) crate.fun_decls;
      global_decls =
        GlobalDeclId.Map.filter (fun id _ -> kept (IdGlobal id)) crate.global_decls;
      trait_decls =
        TraitDeclId.Map.filter (fun id _ -> kept (IdTraitDecl id)) crate.trait_decls;
      trait_impls =
        TraitImplId.Map.filter (fun id _ -> kept (IdTraitImpl id)) crate.trait_impls;
      declarations = Option.map (List.filter_map filter_decl_group) crate.declarations;
    }

(** Leave out the implementations of [FnOnce], [FnMut] and [Fn] for the
    closures that capture a mutable borrow, when nothing refers to them any more
    (witness fork).

    Their methods give back the closure's state with their result, which the
    traits' signatures in the library do not: the implementations would not
    type-check. With {!Config.specialized_mut_patterns}, the generic functions
    the closures are given to are specialized to them, and their models call the
    methods directly, which stay. Only the trait-implementation records are left
    out, and only when no trait reference (outside the closures' own
    implementations and types) mentions them. *)
let drop_unused_closure_impls (crate : crate) : crate =
  if
    !Config.specialized_mut_patterns = []
    && !Config.monomorphized_mut_patterns = []
    && !Config.monomorphized_patterns = []
  then crate
  else
    let has_mut_ref (ty : ty) =
      let found = ref false in
      let v =
        object
          inherit [_] iter_ty
          method! visit_TRef _ _ _ k = if k = RMut then found := true
        end
      in
      v#visit_ty () ty;
      !found
    in
    let mut_closure (id : type_decl_id) =
      match TypeDeclId.Map.find_opt id crate.type_decls with
      | Some { src = ClosureType _; kind = Struct fields; _ } ->
          List.exists (fun (f : field) -> has_mut_ref f.field_ty) fields
      | _ -> false
    in
    let candidates =
      TraitImplId.Map.filter
        (fun _ (impl : trait_impl) ->
          match impl.impl_trait.generics.types with
          | TAdt { id; builtin = None; _ } :: _ -> mut_closure id
          | _ -> false)
        crate.trait_impls
    in
    if TraitImplId.Map.is_empty candidates then crate
    else
      let referenced : trait_impl_id list ref = ref [] in
      let collector =
        object
          inherit [_] iter_crate
          method! visit_trait_impl_id _ id =
            referenced := id :: !referenced
        end
      in
      FunDeclId.Map.iter
        (fun _ (f : fun_decl) -> collector#visit_fun_decl () { f with src = NormalFun })
        crate.fun_decls;
      GlobalDeclId.Map.iter (fun _ g -> collector#visit_global_decl () g) crate.global_decls;
      TraitDeclId.Map.iter (fun _ d -> collector#visit_trait_decl () d) crate.trait_decls;
      TraitImplId.Map.iter
        (fun id impl ->
          if not (TraitImplId.Map.mem id candidates) then collector#visit_trait_impl () impl)
        crate.trait_impls;
      TypeDeclId.Map.iter
        (fun _ (d : type_decl) ->
          match d.src with
          | ClosureType _ -> ()
          | _ -> collector#visit_type_decl () d)
        crate.type_decls;
      let dropped id =
        TraitImplId.Map.mem id candidates && not (List.mem id !referenced)
      in
      let declarations =
        Option.map
          (List.filter_map (fun (g : declaration_group) ->
               match g with
               | TraitImplGroup (NonRecGroup id) when dropped id -> None
               | TraitImplGroup (RecGroup ids) -> (
                   match List.filter (fun id -> not (dropped id)) ids with
                   | [] -> None
                   | ids -> Some (TraitImplGroup (RecGroup ids)))
               | _ -> Some g))
          crate.declarations
      in
      { crate with declarations }

(** Instantiate the regions of the state handles with ['static].

    The opaque types the user marked as handles into the state (see
    {!Config.stateful_type_patterns}) are indices into a state the translation
    threads explicitly. Their lifetime parameters only tie them to the context
    they were obtained from, which the state now models; keeping them makes the
    borrow checker of the symbolic interpreter track links that do not exist in
    the model (for instance when a handle is given to [core::mem::drop]). *)
let erase_state_handle_regions (crate : crate) : crate =
  if !Config.stateful_type_patterns = [] then crate
  else
    let match_name = ExtractName.match_name crate in
    let pats =
      List.map NameMatcher.parse_pattern !Config.stateful_type_patterns
    in
    let is_handle (id : type_decl_id) : bool =
      match TypeDeclId.Map.find_opt id crate.type_decls with
      | None -> false
      | Some decl -> List.exists (fun p -> match_name p decl.item_meta.name) pats
    in
    let visitor =
      object
        inherit [_] map_crate as super

        method! visit_type_decl_ref env (r : type_decl_ref) =
          let r = super#visit_type_decl_ref env r in
          if is_handle r.id then
            let regions = List.map (fun _ -> RStatic) r.generics.regions in
            { r with generics = { r.generics with regions } }
          else r
      end
    in
    visitor#visit_crate () crate

(** Simplify calls to:
    - the blanket [IntoIterator::into_iter] implementation (we replace it with
      an assignment)
    - the blanket [TryInto::try_into] implementation (we replace it with a call
      to the [try_from] method of the required [TryFrom] clause)

    TODO: remove once we have partial monomorphization *)
let simplify_trait_calls (crate : crate) : crate =
  (* Create a map from pattern to method *)
  (* Blanket definition for [into_iter] *)
  let into_iter_pat =
    NameMatcher.parse_pattern
      "core::iter::traits::collect::{core::iter::traits::collect::IntoIterator<@I, \
       @Item, @I>}::into_iter"
  in
  (* Blanket definition for [try_into] *)
  let try_into_pat =
    NameMatcher.parse_pattern
      "core::convert::{core::convert::TryInto<@T, @U, @Error>}::try_into"
  in
  let match_pattern = ExtractName.match_name crate in
  let is_blanket_into_iter = match_pattern into_iter_pat in
  let is_blanket_try_into = match_pattern try_into_pat in

  let try_replace_call (super_visit : unit -> statement_kind) (span : Meta.span)
      (call : call) (dest : place) (on_unwind : block) : statement_kind =
    match call.func with
    | FnOpRegular { kind = Fun fid; generics } -> (
        match FunDeclId.Map.find_opt fid crate.fun_decls with
        | Some d
          when List.length generics.trait_refs > 0 && List.length call.args > 0
          ->
            if is_blanket_into_iter d.item_meta.name then (
              (* Replace the call by an assignment *)
              [%sanity_check] span (List.length call.args = 1);
              let arg = Use (List.hd call.args, NoRetag) in
              Assign (dest, arg))
            else if is_blanket_try_into d.item_meta.name then (
              [%ldebug
                "- call: " ^ call_to_string crate call ^ "\n- generics: "
                ^ generic_args_to_string crate generics];
              (* There should be a single trait ref implementing [TryFrom] *)
              match generics.trait_refs with
              | [ trait_ref ] -> (
                  [%sanity_check] span (trait_ref.binder_regions = []);
                  (* There are two cases depending on whether this is an impl or not *)
                  match trait_ref.binder_value.kind with
                  | TraitImpl { id = impl_id; generics = impl_generics } ->
                      (* Lookup the impl to retrieve the method id *)
                      let impl =
                        [%unwrap_with_span] span
                          (TraitImplId.Map.find_opt impl_id crate.trait_impls)
                          "Internal error"
                      in
                      (* The TryFrom trait has a single method (try_from) *)
                      let method_ref =
                        [%unwrap_with_span] span
                          (List.nth_opt
                             (TraitMethodId.Map.values impl.methods)
                             0)
                          "Internal error"
                      in

                      [%sanity_check] span
                        (method_ref.binder_params = empty_generic_params);

                      [%ldebug
                        "- call: " ^ call_to_string crate call
                        ^ "\n- generics: "
                        ^ generic_args_to_string crate generics
                        ^ "\n- impl.generic_params: "
                        ^ generic_params_to_string crate impl.generics
                        ^ "\n- impl_generics: "
                        ^ generic_args_to_string crate impl_generics
                        ^ "\n- method_ref.binder_params: "
                        ^ generic_params_to_string crate
                            method_ref.binder_params
                        ^ "\n- method_ref.binder_value: "
                        ^ fun_decl_ref_to_string crate method_ref.binder_value
                        ^ "\n "];

                      (* Instantiate *)
                      let subst =
                        [%add_loc] Substitute.make_subst_from_generics
                          (Some span) impl.generics impl_generics
                          (UnknownTrait "UNREACHABLE")
                      in
                      let generics =
                        Substitute.generic_args_substitute subst
                          method_ref.binder_value.generics
                      in

                      (* *)
                      let kind = Fun method_ref.binder_value.id in
                      let func = FnOpRegular { kind; generics } in
                      Call ({ call with func }, dest, on_unwind)
                  | _ ->
                      (* TODO: *)
                      super_visit ())
              | _ -> [%internal_error] span)
            else super_visit ()
        | _ -> super_visit ())
    | _ -> super_visit ()
  in

  (* The map visitor to simplify the calls *)
  let visitor =
    object
      inherit [_] map_crate as super

      (* Keep track of the last span *)
      method! visit_statement _ st = super#visit_statement (Some st.span) st

      method! visit_Call span call dest on_unwind =
        try_replace_call
          (fun _ -> super#visit_Call span call dest on_unwind)
          (Option.get span) call dest on_unwind
    end
  in
  let crate = visitor#visit_crate None crate in

  (* Re-compute the set of used trait impls and fun declarations: by simplifying
     the calls we may have filtered some annoying ones

     Remark: the way we explore the crate is slightly approximative below.
     We should improve it.
  *)
  let used_impls = ref TraitImplId.TreeSet.empty in
  let impls_to_explore = ref [] in
  let used_funs = ref FunDeclId.TreeSet.empty in

  (* First explore the transparent functions *)
  let visitor =
    object
      inherit [_] iter_statement

      method! visit_trait_impl_id _ id =
        if not (TraitImplId.TreeSet.mem id !used_impls) then (
          used_impls := TraitImplId.TreeSet.add id !used_impls;
          impls_to_explore := id :: !impls_to_explore)

      method! visit_fun_decl_id _ id =
        used_funs := FunDeclId.TreeSet.add id !used_funs
    end
  in
  FunDeclId.Map.iter
    (fun _ (f : fun_decl) ->
      if f.item_meta.is_local then visitor#visit_fun_decl_id () f.def_id;
      match f.body with
      | StructuredBody body -> visitor#visit_block () body.body
      | TargetDispatchBody targets ->
          List.iter
            (fun ((_ : string), (fdr : Types.fun_decl_ref)) ->
              visitor#visit_fun_decl_id () fdr.id)
            targets
      | _ -> ())
    crate.fun_decls;

  GlobalDeclId.Map.iter
    (fun _ (d : global_decl) -> visitor#visit_constant_expr () d.value)
    crate.global_decls;

  TraitDeclId.Map.iter
    (fun _ (d : trait_decl) ->
      TraitMethodId.Map.iter
        (fun _ (d : trait_method binder) ->
          Option.iter
            (fun (default : fun_decl_ref) ->
              visitor#visit_fun_decl_id () default.id)
            d.binder_value.default)
        d.methods)
    crate.trait_decls;

  (* Add the local trait impls *)
  TraitImplId.Map.iter
    (fun _ (d : trait_impl) ->
      if d.item_meta.is_local then visitor#visit_trait_impl_id () d.def_id)
    crate.trait_impls;

  (* Explore the impls *)
  while !impls_to_explore <> [] do
    let id = List.hd !impls_to_explore in
    impls_to_explore := List.tl !impls_to_explore;
    match TraitImplId.Map.find_opt id crate.trait_impls with
    | None -> ()
    | Some impl ->
        List.iter
          (visitor#visit_region_binder visitor#visit_trait_ref ())
          impl.implied_trait_refs;
        TraitMethodId.Map.iter
          (fun _ (x : fun_decl_ref binder) ->
            visitor#visit_fun_decl_id () x.binder_value.id)
          impl.methods
  done;

  (* Filter the declaration groups we want to extract *)
  let keep_group (gr : declaration_group) : bool =
    match gr with
    | TraitImplGroup (NonRecGroup id) ->
        if TraitImplId.TreeSet.mem id !used_impls then true else false
    | TraitImplGroup (RecGroup ids) ->
        if List.exists (fun id -> TraitImplId.TreeSet.mem id !used_impls) ids
        then true
        else false
    | FunGroup (NonRecGroup id) ->
        if FunDeclId.TreeSet.mem id !used_funs then true else false
    | FunGroup (RecGroup ids) ->
        if List.exists (fun id -> FunDeclId.TreeSet.mem id !used_funs) ids then
          true
        else false
    | _ -> true
  in
  let declarations =
    Some (List.filter keep_group (Option.get crate.declarations))
  in

  (* *)
  { crate with declarations }

(** Repair the return lifetime of closure trait implementations.

    Charon sometimes fails to retrieve the lifetime constraints between the
    captured state and the output of a closure. When the captured fields use
    exactly one lifetime ['a], this temporary (ad-hoc) fix changes:
    {[
      call_mut<'a, 'b, 'c>(v@1 : &'c mut closure<'a, 'b>) -> &'b T
    ]}
    to:
    {[
      call_mut<'a, 'b, 'c>(v@1 : &'c mut closure<'a, 'b>) -> &'a T
    ]}

    The same repair applies to [call] and [call_once].

    See https://github.com/AeneasVerif/aeneas/issues/804 and
    https://github.com/AeneasVerif/charon/issues/1040.

    TODO: remove once the Charon issue is fixed. *)
let fix_closure_lifetimes (crate : crate) (f : fun_decl) : fun_decl =
  (* Decompose the type of the first argument (it should be the state).
     Look at the captured fields and return the unique lifetime mentioned
     therein, if there is one. Note that the closure adt may have lifetimes
     params not used in its fields. *)
  let find_input_region (ty : ty) =
    match ty with
    | TAdt { id; generics; builtin = None }
    | TRef (_, TAdt { id; generics; builtin = None }, _) -> (
        match TypeDeclId.Map.find_opt id crate.type_decls with
        | Some ({ src = ClosureType _; _ } as decl) -> (
            let fields =
              Substitute.type_decl_get_instantiated_variants_fields_types
                f.item_meta.span decl generics
              |> List.concat_map snd
            in
            let regions = ref RegionSet.empty in
            let visitor =
              object
                inherit [_] iter_ty
                method! visit_region _ r = regions := RegionSet.add r !regions
              end
            in
            List.iter (visitor#visit_ty ()) fields;
            match RegionSet.elements !regions with
            | [ RVar (Free _ as rid) ] -> Some rid
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  match f.signature.inputs with
  | [] -> f
  | first_input :: _ -> (
      match (find_input_region first_input, f.signature.output) with
      | Some input_rid, TRef (RVar _, ref_ty, kind) ->
          (* TODO: support more cases for the output? *)
          let output = TRef (RVar input_rid, ref_ty, kind) in
          (* Remark: we don't have to remove the region we substitute from the region
             parameters *)
          let signature = { f.signature with output } in
          let f = { f with signature } in
          [%ltrace
            let env = Print.crate_to_fmt_env crate in
            "Updated: " ^ Print.fun_decl_to_string env "" " " f];
          f
      | _, _ -> f)

(** Fill in erased lifetime arguments on closure types in function signatures.

    For example, the user may write:
    {[
      fn f<'a>(x: &'a u8) -> impl Fn() -> u8 + 'a {
        move || *x
      }
    ]}
    Charon resolves the opaque [impl Fn()] return type to the generated closure
    type, but leaves its lifetime argument erased:
    {[
      struct f::closure<'a> {
        _0 : &'a u8,
      }

      fn f<'a>(x : &'a u8) -> make::closure<'_>
    ]}
    The return type should instead be [f::closure<'a>].

    We can repair the signature when it binds exactly one region parameter: in
    that case every erased region argument of a closure type must refer to that
    region. With several region parameters, we cannot determine which lifetime
    the closure captured and leave the signature unchanged. Also note that the
    closure type may be nested inside another type, such as
    [Map<Range<i32>, f::closure<'_>>], so we have to be quite general.

    This complements [fix_closure_lifetimes], which repairs the generated
    closure methods rather than the function creating the closure.

    See https://github.com/AeneasVerif/charon/issues/1040 and
    https://github.com/AeneasVerif/aeneas/issues/1207.

    TODO: remove once the Charon issue is fixed. *)
let fix_closure_signature_regions (crate : crate) (f : fun_decl) : fun_decl =
  match f.generics.regions with
  | [ rp ] ->
      (* Only one region parameter: we can eventually fix *)
      let region = RVar (Free rp.index) in
      let updated = ref false in
      let is_closure_ty (id : TypeDeclId.id) : bool =
        match TypeDeclId.Map.find_opt id crate.type_decls with
        | Some { src = ClosureType _; _ } -> true
        | _ -> false
      in
      let visitor =
        object
          inherit [_] map_ty as super

          method! visit_TAdt env tref =
            let tref =
              if is_closure_ty tref.id then
                let regions =
                  List.map
                    (fun region0 ->
                      match region0 with
                      | RErased ->
                          updated := true;
                          region
                      | _ -> region0)
                    tref.generics.regions
                in
                { tref with generics = { tref.generics with regions } }
              else tref
            in
            super#visit_TAdt env tref
        end
      in
      let inputs = List.map (visitor#visit_ty ()) f.signature.inputs in
      let output = visitor#visit_ty () f.signature.output in
      if !updated then begin
        let signature = { f.signature with inputs; output } in
        let f = { f with signature } in
        [%ltrace
          let env = Print.crate_to_fmt_env crate in
          "Updated: " ^ Print.fun_decl_to_string env "" " " f];
        f
      end
      else f
  | _ -> f

(** Replace the reads of anonymous constants (i.e., the promoted constants) with
    calls to their initializers. Ex.:

    {[
      // Before
      x := copy { promoted_const }

          ~~>

      // After
      tmp := promoted_const ();
      x := move tmp
    ]}

    We need to introduce an auxiliary variable (rather than directly
    transforming the above statement into [x := promoted_const ()]) because the
    anonymous constant may appear anywhere in the statement, and in particular
    inside an arbitrary place. For instance, we may have to read a field of the
    constant through a dereference, like in [x := copy (( *promoted_const).f)]:
    we then generate:
    {[
      tmp := promoted_const ();
      x := copy (( *tmp).f)
    ]}

    This transformation is valid because the initializers of the anonymous
    constants are not allowed to have side effects: evaluating the initializer
    at the place where the constant is read (possibly several times) is thus
    equivalent to reading a value which was computed once and for all.

    We preserve the global declarations of the anonymous constants: we simply
    ignore them at extraction time (the calls to their initializers are later
    inlined, see [PureMicroPassesGeneral.inline_anon_const_initializers]).

    Remark: the new statements all have the id 0: this pass requires to refresh
    the ids later. *)
let anon_consts_to_calls (crate : crate) : crate =
  (* Retrieve the anonymous constants and their initializers *)
  let anon_consts =
    GlobalDeclId.Map.filter_map
      (fun _ (g : global_decl) ->
        match g.global_kind with
        | AnonConst -> Charon.GAstUtils.init_fun_id_of_global g
        | _ -> None)
      crate.global_decls
  in
  let update_fun (f : fun_decl) : fun_decl =
    match f.body with
    | StructuredBody body ->
        let new_locals = ref [] in
        let _, gen =
          LocalId.mk_stateful_generator_starting_at_id
            (LocalId.of_int (List.length body.locals.locals))
        in
        let fresh_local ty =
          let local =
            {
              index = gen ();
              (* The types of the locals must have erased regions (this
                 includes the static region) *)
              local_ty = TypesUtils.ty_erase_regions ty;
              name = None;
              span = f.item_meta.span;
              is_mutable = true;
              borrowck_constraints = [];
              drop_flag_for = None;
            }
          in
          new_locals := local :: !new_locals;
          local.index
        in
        let update_statement (st : statement) : statement list =
          let span = st.span in
          let new_statements = ref [] in
          (* Introduce a call to the initializer of the anonymous constant, if
             the global is one *)
          let call_initializer (gref : global_decl_ref) (ty : ty) : place option
              =
            match GlobalDeclId.Map.find_opt gref.id anon_consts with
            | Some init_id ->
                let dest = { kind = PlaceLocal (fresh_local ty); ty } in
                let call =
                  {
                    func =
                      FnOpRegular
                        { kind = Fun init_id; generics = gref.generics };
                    args = [];
                    safety = Inherit;
                  }
                in
                let on_unwind =
                  { span; block_id = BlockId.zero; statements = [] }
                in
                new_statements :=
                  {
                    span;
                    statement_id = StatementId.zero;
                    kind = Call (call, dest, on_unwind);
                    comments_before = [];
                  }
                  :: !new_statements;
                Some dest
            | None -> None
          in
          let visitor =
            object
              inherit [_] map_statement as super

              (* The nested statements are handled by [map_statement] *)
              method! visit_block _ b = b

              method! visit_Constant env (cv : constant_expr) =
                match cv.kind with
                | CGlobal gref -> (
                    match call_initializer gref cv.ty with
                    | Some dest -> Move dest
                    | None -> super#visit_Constant env cv)
                | _ -> super#visit_Constant env cv

              method! visit_place env (p : place) =
                match p.kind with
                | PlaceGlobal gref -> (
                    match call_initializer gref p.ty with
                    | Some dest -> dest
                    | None -> super#visit_place env p)
                | _ -> super#visit_place env p
            end
          in
          let st = visitor#visit_statement () st in
          List.rev (st :: !new_statements)
        in
        let body_body = map_statement update_statement body.body in
        let body =
          StructuredBody
            {
              body with
              body = body_body;
              locals =
                {
                  body.locals with
                  locals = body.locals.locals @ List.rev !new_locals;
                };
            }
        in
        { f with body }
    | _ -> f
  in
  { crate with fun_decls = FunDeclId.Map.map update_fun crate.fun_decls }

(** The anonymous constants (i.e., the promoted constants) are replaced with
    calls to their initializers by [anon_consts_to_calls]. The output type of
    those initializers contains erased regions: we replace them with fresh
    region parameters (and update the call sites accordingly) so that we can
    treat them like normal function calls. *)
let fix_anon_const_initializers (crate : crate) (f : fun_decl) : fun_decl =
  let is_anon_const_initializer =
    fun_decl_is_anon_const_initializer crate.global_decls
  in
  (* Count the erased regions in the output of a function *)
  let count_erased (ty : ty) : int =
    let n = ref 0 in
    let visitor =
      object
        inherit [_] iter_ty
        method! visit_RErased _ = incr n
      end
    in
    visitor#visit_ty () ty;
    !n
  in
  (* Update the calls to the anonymous constant initializers *)
  let visitor =
    object
      inherit [_] map_statement as super

      method! visit_fn_ptr env (fn_ptr : fn_ptr) =
        match fn_ptr.kind with
        | Fun fid -> (
            match FunDeclId.Map.find_opt fid crate.fun_decls with
            | Some callee when is_anon_const_initializer callee ->
                let n = count_erased callee.signature.output in
                let regions =
                  fn_ptr.generics.regions @ List.init n (fun _ -> RErased)
                in
                { fn_ptr with generics = { fn_ptr.generics with regions } }
            | _ -> super#visit_fn_ptr env fn_ptr)
        | _ -> super#visit_fn_ptr env fn_ptr
    end
  in
  let body =
    match f.body with
    | StructuredBody body ->
        StructuredBody { body with body = visitor#visit_block () body.body }
    | body -> body
  in
  let f = { f with body } in
  (* Update the signature *)
  if is_anon_const_initializer f then
    let new_regions = ref [] in
    let next_index =
      ref
        (List.fold_left
           (fun n (rp : region_param) -> max n (RegionId.to_int rp.index + 1))
           0 f.generics.regions)
    in
    let visitor =
      object
        inherit [_] map_ty

        method! visit_RErased _ =
          let index = RegionId.of_int !next_index in
          incr next_index;
          new_regions :=
            {
              index;
              name = None;
              variance = VaUnknown;
              mutability = LtUnknown;
              late_bound = false;
            }
            :: !new_regions;
          RVar (Free index)
      end
    in
    let output = visitor#visit_ty () f.signature.output in
    let regions = f.generics.regions @ List.rev !new_regions in
    {
      f with
      signature = { f.signature with output };
      generics = { f.generics with regions };
    }
  else f

(** See {!Config.erase_dyn_types}. *)
let erase_dyn_types (crate : crate) : crate =
  if not !Config.erase_dyn_types then crate
  else
    let visitor =
      object
        inherit [_] map_crate as super

        method! visit_ty env (ty : ty) =
          match ty with
          | TDynTrait _ -> TypesUtils.mk_unit_ty
          | _ -> super#visit_ty env ty
      end
    in
    visitor#visit_crate () crate

(** Capture by value what a closure captures by mutable reference, when the
    captured variable is dead once the closure is built (witness fork).

    A closure that captures [x] by [&mut] holds a mutable borrow inside a value
    borrowed mutably by [FnMut::call_mut]: a nested borrow, which Aeneas does not
    support. When [x] is not used after the closure is built (and the closure is
    not built in a loop), moving [x] into the closure instead is equivalent: the
    closure is the only one to read and write it, through its state. The field
    of the closure becomes [T] instead of [&mut T], the closure is built with
    [move x], and [*(state.i)] becomes [state.i] in the closure's methods. *)
let mut_captures_by_value (crate : crate) : crate =
  if not !Config.mut_captures_by_value then crate
  else
    (* Candidate fields: [&mut T] with [T] without regions, in closure states *)
    let candidates : (type_decl_id, (FieldId.id * ty) list) Hashtbl.t = Hashtbl.create 8 in
    TypeDeclId.Map.iter
      (fun id (d : type_decl) ->
        match (d.src, d.kind) with
        | ClosureType _, Struct fields ->
            let c =
              List.concat
                (List.mapi
                   (fun i (f : field) ->
                     match f.field_ty with
                     | TRef (_, t, RMut) when TypesUtils.ty_no_regions t ->
                         [ (FieldId.of_int i, t) ]
                     | _ -> [])
                   fields)
            in
            if c <> [] then Hashtbl.add candidates id c
        | _ -> ())
      crate.type_decls;
    if Hashtbl.length candidates = 0 then crate
    else
      (* Check every construction site; collect the rewrites *)
      let ok : (type_decl_id, bool) Hashtbl.t = Hashtbl.create 8 in
      Hashtbl.iter (fun id _ -> Hashtbl.replace ok id true) candidates;
      let local_used_in (l : local_id) (st : statement) : bool =
        let v =
          object
            inherit [_] iter_statement
            method! visit_StorageLive _ _ = ()
            method! visit_StorageDead _ _ = ()
            method! visit_PlaceLocal _ id = if id = l then raise Found
          end
        in
        try v#visit_statement () st; false with Found -> true
      in
      (* Does a statement read [x] (other than overwriting it, borrowing it
         mutably to build a closure, or its storage markers)? Only the
         statement's own operands are looked at, not its sub-blocks. *)
      let reads_local (x : local_id) (st : statement) : bool =
        let rv_uses (rv : rvalue) =
          local_used_in x { st with kind = Assign ({ kind = PlaceLocal (LocalId.of_int 0); ty = TypesUtils.mk_unit_ty }, rv) }
        in
        match st.kind with
        | Loop _ | Nop | StorageLive _ | StorageDead _ -> false
        | Assign ({ kind = PlaceLocal y; _ }, rv) when y = x -> rv_uses rv
        | Assign (_, RvRef ({ kind = PlaceLocal y; _ }, (BMut | BTwoPhaseMut), _)) when y = x -> false
        | Switch (d, _) -> local_used_in x { st with kind = Switch (d, []) }
        | Call (c, dst, _) -> local_used_in x { st with kind = Call (c, dst, { span = st.span; block_id = BlockId.zero; statements = [] }) }
        | Drop (pl, fp, dk, _) -> local_used_in x { st with kind = Drop (pl, fp, dk, { span = st.span; block_id = BlockId.zero; statements = [] }) }
        | Panic (c, _) -> local_used_in x { st with kind = Panic (c, { span = st.span; block_id = BlockId.zero; statements = [] }) }
        | _ -> local_used_in x st
      in
      (* Pre-order flattening with the loop depth *)
      let flatten (b : block) : (statement * int) list =
        let acc = ref [] in
        let rec go_block d (b : block) = List.iter (go_st d) b.statements
        and go_st d st =
          acc := (st, d) :: !acc;
          match st.kind with
          | Loop l -> go_block (d + 1) l
          | Switch (_, bl) -> List.iter (go_block d) bl
          | Call (_, _, b) | Panic (_, b) | Drop (_, _, _, b) -> go_block d b
          | _ -> ()
        in
        go_block 0 b;
        List.rev !acc
      in
      (* The borrow [_k = &mut x] that defines an operand of an aggregate *)
      let borrowed_local (sts : (statement * int) list) (k : local_id) : local_id option =
        List.find_map
          (fun ((st : statement), _) ->
            match st.kind with
            | Assign ({ kind = PlaceLocal k'; _ }, RvRef ({ kind = PlaceLocal x; _ }, (BMut | BTwoPhaseMut), _))
              when k' = k -> Some x
            | _ -> None)
          sts
      in
      (* (function, statement id of the borrow) to remove, and aggregate operands to replace *)
      let rewrites : (FunDeclId.id * (local_id * local_id) list) list ref = ref [] in
      FunDeclId.Map.iter
        (fun fid (f : fun_decl) ->
          match f.body with
          | StructuredBody body ->
              let sts = flatten body.body in
              let pairs = ref [] in
              List.iteri
                (fun _ ((st : statement), _) ->
                  match st.kind with
                  | Assign (_, Aggregate (AggregatedAdt ({ id; _ }, None, None), ops))
                    when Hashtbl.mem candidates id ->
                      let cands = Hashtbl.find candidates id in
                      List.iter
                        (fun (fld, _) ->
                          let good =
                            match List.nth_opt ops (FieldId.to_int fld) with
                            | Some (Move { kind = PlaceLocal k; _ }) -> (
                                match borrowed_local sts k with
                                | Some x ->
                                    if List.exists (fun (st, _) -> reads_local x st) sts then false
                                    else (pairs := (k, x) :: !pairs; true)
                                | None -> false)
                            | _ -> false
                          in
                          if not good then Hashtbl.replace ok id false)
                        cands
                  | _ -> ())
                sts;
              if !pairs <> [] then rewrites := (fid, !pairs) :: !rewrites
          | _ -> ())
        crate.fun_decls;
      let fields_of id =
        if Hashtbl.find_opt ok id = Some true then Hashtbl.find_opt candidates id else None
      in
      (* Rewrite the places: [*(s.i)] becomes [s.i], of type [T] *)
      let place_visitor =
        object
          inherit [_] map_statement as super

          method! visit_place env (p : place) =
            let p = super#visit_place env p in
            let field_info (base : place) (fld : field_id) =
              match base.ty with
              | TAdt { id; _ } -> (
                  match fields_of id with
                  | Some l -> List.assoc_opt fld l
                  | None -> None)
              | _ -> None
            in
            match p.kind with
            | PlaceProjection ({ kind = PlaceProjection (base, Field (None, fld)); _ }, Deref) -> (
                match field_info base fld with
                | Some t -> { kind = PlaceProjection (base, Field (None, fld)); ty = t }
                | None -> p)
            | PlaceProjection (base, Field (None, fld)) -> (
                match field_info base fld with
                | Some t -> { p with ty = t }
                | None -> p)
            | _ -> p
        end
      in
      let fun_decls =
        FunDeclId.Map.map
          (fun (f : fun_decl) ->
            match f.body with
            | StructuredBody body ->
                let pairs = Option.value ~default:[] (List.assoc_opt f.def_id !rewrites) in
                (* Only the pairs feeding closures that are rewritten *)
                let stv =
                  object
                    inherit [_] map_statement as super

                    method! visit_statement env st =
                      let st = super#visit_statement env st in
                      match st.kind with
                      | Assign (dst, Aggregate ((AggregatedAdt ({ id; _ }, None, None) as ak), ops))
                        when fields_of id <> None ->
                          let ops =
                            List.map
                              (fun (op : operand) ->
                                match op with
                                | Move { kind = PlaceLocal k; _ } -> (
                                    match List.assoc_opt k pairs with
                                    | Some x ->
                                        let ty =
                                          (List.find (fun (l : local) -> l.index = x) body.locals.locals).local_ty
                                        in
                                        Move { kind = PlaceLocal x; ty }
                                    | None -> op)
                                | _ -> op)
                              ops
                          in
                          { st with kind = Assign (dst, Aggregate (ak, ops)) }
                      | Assign ({ kind = PlaceLocal k; _ }, RvRef (_, (BMut | BTwoPhaseMut), _))
                        when List.mem_assoc k pairs ->
                          { st with kind = Nop }
                      | _ -> st
                  end
                in
                let b = stv#visit_block () body.body in
                let b = place_visitor#visit_block () b in
                (* A copy of the reference in a field, [_k = read s.i], is a
                   reborrow: it becomes [_k = &mut s.i] *)
                let reborrow =
                  object
                    inherit [_] map_statement as super

                    method! visit_statement env st =
                      let st = super#visit_statement env st in
                      match st.kind with
                      | Assign
                          ( ({ ty = TRef (_, _, RMut); _ } as dst),
                            Use
                              ( ( Read ({ kind = PlaceProjection (base, Field (None, fld)); _ } as p)
                                | Copy (({ kind = PlaceProjection (base, Field (None, fld)); _ } as p), _)
                                | Move ({ kind = PlaceProjection (base, Field (None, fld)); _ } as p) ),
                                _ ) ) -> (
                          match base.ty with
                          | TAdt { id; _ } when
                              (match fields_of id with
                               | Some l -> List.mem_assoc fld l
                               | None -> false) ->
                              { st with kind = Assign (dst, RvRef (p, BMut, Constant mk_unit_const)) }
                          | _ -> st)
                      | _ -> st
                  end
                in
                let b = reborrow#visit_block () b in
                { f with body = StructuredBody { body with body = b } }
            | _ -> f)
          crate.fun_decls
      in
      let type_decls =
        TypeDeclId.Map.map
          (fun (d : type_decl) ->
            match (fields_of d.def_id, d.kind) with
            | Some l, Struct fields ->
                let fields =
                  List.mapi
                    (fun i (fl : field) ->
                      match List.assoc_opt (FieldId.of_int i) l with
                      | Some t -> { fl with field_ty = t }
                      | None -> fl)
                    fields
                in
                { d with kind = Struct fields }
            | _ -> d)
          crate.type_decls
      in
      { crate with fun_decls; type_decls }

let apply_passes (crate : crate) : crate =
  (* Passes that apply to the whole crate *)
  let crate = exclude_items crate in
  let crate = erase_dyn_types crate in
  let crate = mut_captures_by_value crate in
  let crate = update_array_default crate in
  let crate = anon_consts_to_calls crate in
  let crate = specialize_opaque_functions crate in
  let crate = devirtualize_stateful_trait_calls crate in
  let crate = state_handle_drops crate in
  let crate = erase_state_handle_regions crate in
  let crate = state_handle_refs_to_shared crate in
  let crate = prune_struct_fields crate in
  let crate = remove_unreachable_items crate in
  let crate = drop_unused_closure_impls crate in
  let crate = shared_refs_to_values crate in
  let crate = remove_unused_region_params crate in
  (* Passes that apply to individual function bodies *)
  let function_passes =
    [
      ("fix_closure_lifetimes", fix_closure_lifetimes);
      ("fix_closure_signature_regions", fix_closure_signature_regions);
      ("fix_anon_const_initializers", fix_anon_const_initializers);
      ("erase_body_regions", erase_body_regions);
      ("remove_unreachable", remove_unreachable);
      ("end_loop_iterator_borrows", end_loop_iterator_borrows);
      ("update_loop", update_loops);
      ("remove_useless_joins", remove_useless_joins);
      ( "remove_shallow_borrows_storage_live_dead",
        remove_shallow_borrows_storage_live_dead );
      ("simplify_panics", simplify_panics);
      ("decompose_global_accesses", decompose_global_accesses);
      ("refresh_statement_ids", refresh_statement_ids);
    ]
  in
  (* Attempt to apply a pass: if it fails we replace the body by [None] *)
  let apply_function_pass (pass_name : string)
      (pass : crate -> fun_decl -> fun_decl) (f : fun_decl) =
    try
      let f = pass crate f in
      [%ltrace
        let env = Print.crate_to_fmt_env crate in
        "After applying [" ^ pass_name ^ "]:\n"
        ^ Print.fun_decl_to_string env "" " " f];
      f
    with CFailure e ->
      (* The error was already registered, we don't need to register it twice.
         However, we replace the body of the function, and save an error to
         report to the user the fact that we will ignore the function body *)
      let fmt = Print.crate_to_fmt_env crate in
      let name = Print.name_to_string fmt f.item_meta.name in
      [%save_error] f.item_meta.span
        ("Ignoring the body of '" ^ name ^ "' because of previous error");
      let msg =
        Errors.format_error_message_with_file_line e.file e.line e.span e.msg
      in
      { f with body = ErrorBody { span = f.item_meta.span; msg } }
  in
  let fun_decls : fun_decl FunDeclId.Map.t =
    let num_decls = FunDeclId.Map.cardinal crate.fun_decls in
    ProgressBar.with_reporter num_decls "Applied prepasses: " (fun report ->
        FunDeclId.Map.map
          (fun f ->
            [%ltrace
              let env = Print.crate_to_fmt_env crate in
              "Before applying the prepasses:\n"
              ^ Print.fun_decl_to_string env "" " " f];
            let f : fun_decl =
              List.fold_left
                (fun f (name, pass) -> apply_function_pass name pass f)
                f function_passes
            in
            report 1;
            f)
          crate.fun_decls)
  in
  let crate = { crate with fun_decls } in
  let crate = strip_unnecessary_target_suffixes crate in
  let crate = filter_marker_traits crate in
  let crate = filter_type_aliases crate in
  let crate = remove_vtables crate in
  let crate = rename_type_vars crate in
  let crate = simplify_trait_calls crate in
  [%ltrace "After pre-passes:\n" ^ Print.crate_to_string crate ^ "\n"];
  crate
