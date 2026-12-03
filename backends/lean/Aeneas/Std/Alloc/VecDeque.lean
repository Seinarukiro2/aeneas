/- `alloc::collections::vec_deque` -/
module
public import Aeneas.Std.Core.Iter
public import Aeneas.Std.Core.Ops
public import Aeneas.Std.Alloc.Vec.IntoIter
public section

/-!
# `VecDeque`

A `VecDeque` is modelled by its elements from front to back: where they sit in the ring buffer
is not observable through the methods below. The length is bounded by `Usize.max`, as `len`
returns a `usize`; `push_back` panics past it (Rust aborts or panics with a capacity overflow
much earlier, for want of memory).

The iterators are modelled by what they have left to give. The mutable iterator, like
`core.slice.iter.IterMut`, keeps the whole deque and a position: its `next` returns the element
together with the backward function that writes the updated element back (`mutRegions`).
-/

namespace Aeneas.Std

open Result

@[rust_type "alloc::collections::vec_deque::VecDeque" (keepParams := [true, false])]
structure alloc.collections.vec_deque.VecDeque (T : Type u) where
  val : List T

namespace alloc.collections.vec_deque

@[rust_type "alloc::collections::vec_deque::into_iter::IntoIter" (keepParams := [true, false])]
structure into_iter.IntoIter (T : Type u) where
  val : List T

@[rust_type "alloc::collections::vec_deque::iter::Iter"]
structure iter.Iter (T : Type u) where
  val : List T

@[rust_type "alloc::collections::vec_deque::iter_mut::IterMut" (mutRegions := #[0])]
structure iter_mut.IterMut (T : Type u) where
  deque : List T
  i : Nat := 0

@[expose, rust_fun
  "alloc::collections::vec_deque::{core::default::Default<alloc::collections::vec_deque::VecDeque<@T, alloc::alloc::Global>>}::default"]
def VecDeque.default (T : Type u) : Result (VecDeque T) := ok ⟨[]⟩

@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, alloc::alloc::Global>}::new"]
def VecDeque.new (T : Type u) : Result (VecDeque T) := ok ⟨[]⟩

@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::len"
  (keepParams := [true, false])]
def VecDeque.len {T : Type u} (v : VecDeque T) : Result Usize :=
  if h : v.val.length ≤ Usize.max then ok (Usize.ofNatCore v.val.length (by scalar_tac))
  else fail .integerOverflow

@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::is_empty"
  (keepParams := [true, false])]
def VecDeque.is_empty {T : Type u} (v : VecDeque T) : Result Bool := ok v.val.isEmpty

@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::get"
  (keepParams := [true, false])]
def VecDeque.get {T : Type u} (v : VecDeque T) (i : Usize) : Result (Option T) :=
  ok v.val[i.val]?

@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::front"
  (keepParams := [true, false])]
def VecDeque.front {T : Type u} (v : VecDeque T) : Result (Option T) := ok v.val.head?

@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::back"
  (keepParams := [true, false])]
def VecDeque.back {T : Type u} (v : VecDeque T) : Result (Option T) := ok v.val.getLast?

@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::pop_front"
  (keepParams := [true, false])]
def VecDeque.pop_front {T : Type u} (v : VecDeque T) : Result (Option T × VecDeque T) :=
  match v.val with
  | [] => ok (none, v)
  | x :: l => ok (some x, ⟨l⟩)

@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::pop_back"
  (keepParams := [true, false])]
def VecDeque.pop_back {T : Type u} (v : VecDeque T) : Result (Option T × VecDeque T) :=
  ok (v.val.getLast?, ⟨v.val.dropLast⟩)

@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::push_back"
  (keepParams := [true, false])]
def VecDeque.push_back {T : Type u} (v : VecDeque T) (x : T) : Result (VecDeque T) :=
  if v.val.length < Usize.max then ok ⟨v.val ++ [x]⟩ else fail .panic

@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::push_front"
  (keepParams := [true, false])]
def VecDeque.push_front {T : Type u} (v : VecDeque T) (x : T) : Result (VecDeque T) :=
  if v.val.length < Usize.max then ok ⟨x :: v.val⟩ else fail .panic

@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::clear"
  (keepParams := [true, false])]
def VecDeque.clear {T : Type u} (_ : VecDeque T) : Result (VecDeque T) := ok ⟨[]⟩

/-- `retain` calls the predicate once on each element, from front to back, and keeps the
    elements it holds for. -/
def VecDeque.retainList {T F : Type _} (inst : core.ops.function.FnMut F T Bool) (f : F) :
    List T → Result (List T × F)
  | [] => ok ([], f)
  | x :: l => do
    let (b, f) ← inst.call_mut f x
    let (l, f) ← VecDeque.retainList inst f l
    ok (if b then x :: l else l, f)

@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::retain"
  (keepParams := [true, false, true])]
def VecDeque.retain {T F : Type _} (inst : core.ops.function.FnMut F T Bool)
    (v : VecDeque T) (f : F) : Result (VecDeque T) := do
  let (l, _) ← VecDeque.retainList inst f v.val
  ok ⟨l⟩

/-- The loop of `<[T]>::binary_search_by` (Rust's `core::slice`): halve `size`, keeping `base`
    unless the element at `base + size / 2` compares `Greater`. -/
def VecDeque.searchLoop {T F : Type _} (inst : core.ops.function.FnMut F T Ordering) (l : List T) :
    Nat → Nat → Nat → F → Result (Nat × F)
  | 0, _, base, f => ok (base, f)
  | fuel + 1, size, base, f =>
    if size > 1 then
      let half := size / 2
      let mid := base + half
      match l[mid]? with
      | none => fail .panic
      | some x => do
        let (c, f) ← inst.call_mut f x
        VecDeque.searchLoop inst l fuel (size - half) (if c = .gt then base else mid) f
    else ok (base, f)

/-- `binary_search_by`, as Rust's `<[T]>::binary_search_by` on the deque's elements in order:
    the same comparisons in the same order, so the same result whether or not the deque is
    sorted. Rust's `VecDeque` searches its two internal slices; a deque built by pushing at the
    back (as one read from bytes is) has all its elements in the first, which this models. -/
@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::binary_search_by"
  (keepParams := [true, false, true])]
def VecDeque.binary_search_by {T F : Type _} (inst : core.ops.function.FnMut F T Ordering)
    (v : VecDeque T) (f : F) : Result (core.result.Result Usize Usize) := do
  if v.val.length = 0 then ok (.Err 0#usize)
  else
    let (base, f) ← VecDeque.searchLoop inst v.val v.val.length v.val.length 0 f
    match v.val[base]? with
    | none => fail .panic
    | some x => do
      let (c, _) ← inst.call_mut f x
      let r := if c = .lt then base + 1 else base
      if h : r ≤ Usize.max then
        let i := Usize.ofNatCore r (by scalar_tac)
        ok (if c = .eq then .Ok i else .Err i)
      else fail .integerOverflow

@[expose, rust_fun
  "alloc::collections::vec_deque::{core::ops::index::Index<alloc::collections::vec_deque::VecDeque<@T, @A>, usize, @T>}::index"
  (keepParams := [true, false])]
def VecDeque.index {T : Type u} (v : VecDeque T) (i : Usize) : Result T :=
  match v.val[i.val]? with
  | some x => ok x
  | none => fail .panic

@[expose, rust_fun
  "alloc::collections::vec_deque::{core::ops::index::IndexMut<alloc::collections::vec_deque::VecDeque<@T, @A>, usize, @T>}::index_mut"
  (keepParams := [true, false])]
def VecDeque.index_mut {T : Type u} (v : VecDeque T) (i : Usize) :
    Result (T × (T → VecDeque T)) :=
  match v.val[i.val]? with
  | some x => ok (x, fun y => ⟨v.val.set i.val y⟩)
  | none => fail .panic

@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::iter"
  (keepParams := [true, false])]
def VecDeque.iter {T : Type u} (v : VecDeque T) : Result (iter.Iter T) := ok ⟨v.val⟩

@[expose, rust_fun
  "alloc::collections::vec_deque::{alloc::collections::vec_deque::VecDeque<@T, @A>}::iter_mut"
  (keepParams := [true, false])]
def VecDeque.iter_mut {T : Type u} (v : VecDeque T) :
    Result (iter_mut.IterMut T × (iter_mut.IterMut T → VecDeque T)) :=
  ok ({ deque := v.val }, fun it => ⟨it.deque⟩)

@[expose, rust_fun
  "alloc::collections::vec_deque::{core::iter::traits::collect::IntoIterator<alloc::collections::vec_deque::VecDeque<@T, @A>, @T, alloc::collections::vec_deque::into_iter::IntoIter<@T, @A>>}::into_iter"
  (keepParams := [true, false])]
def VecDeque.into_iter {T : Type u} (v : VecDeque T) : Result (into_iter.IntoIter T) :=
  ok ⟨v.val⟩

@[expose, rust_fun
  "alloc::collections::vec_deque::{core::iter::traits::collect::IntoIterator<alloc::collections::vec_deque::VecDeque<@T, @A>, &'a @T, alloc::collections::vec_deque::iter::Iter<@T>>}::into_iter"
  (keepParams := [true, false])]
def VecDeque.into_iter_shared {T : Type u} (v : VecDeque T) : Result (iter.Iter T) :=
  ok ⟨v.val⟩

@[expose, rust_fun
  "alloc::collections::vec_deque::into_iter::{core::iter::traits::iterator::Iterator<alloc::collections::vec_deque::into_iter::IntoIter<@T, @A>, @T>}::next"
  (keepParams := [true, false])]
def into_iter.IntoIter.next {T : Type u} (it : into_iter.IntoIter T) :
    Result (Option T × into_iter.IntoIter T) :=
  match it.val with
  | [] => ok (none, it)
  | x :: l => ok (some x, ⟨l⟩)

@[expose, rust_fun
  "alloc::collections::vec_deque::iter::{core::iter::traits::iterator::Iterator<alloc::collections::vec_deque::iter::Iter<@T>, &'a @T>}::next"]
def iter.Iter.next {T : Type u} (it : iter.Iter T) : Result (Option T × iter.Iter T) :=
  match it.val with
  | [] => ok (none, it)
  | x :: l => ok (some x, ⟨l⟩)

@[expose, rust_fun
  "alloc::collections::vec_deque::iter::{core::iter::traits::double_ended::DoubleEndedIterator<alloc::collections::vec_deque::iter::Iter<@T>, &'_ @T>}::next_back"]
def iter.Iter.next_back {T : Type u} (it : iter.Iter T) : Result (Option T × iter.Iter T) :=
  ok (it.val.getLast?, ⟨it.val.dropLast⟩)

@[expose, rust_fun
  "alloc::collections::vec_deque::iter_mut::{core::iter::traits::iterator::Iterator<alloc::collections::vec_deque::iter_mut::IterMut<'a, @T>, &'a mut @T>}::next"]
def iter_mut.IterMut.next {T : Type u} (it : iter_mut.IterMut T) :
    Result (Option T × iter_mut.IterMut T × (iter_mut.IterMut T → Option T → iter_mut.IterMut T)) :=
  match it.deque[it.i]? with
  | some x =>
    let i := it.i
    ok (some x, { it with i := i + 1 }, fun it' o =>
      match o with
      | none => it'
      | some y => { it' with deque := it'.deque.set i y })
  | none => ok (none, it, fun it' _ => it')

/-- Collect the elements an iterator gives. -/
def VecDeque.iterToList {T I : Type _} (inst : core.iter.traits.iterator.Iterator I T)
    (it : I) (acc : List T) : Result (List T) := do
  let (o, it) ← inst.next it
  match o with
  | none => ok acc.reverse
  | some x => VecDeque.iterToList inst it (x :: acc)
partial_fixpoint

@[expose, rust_fun
  "alloc::collections::vec_deque::{core::iter::traits::collect::FromIterator<alloc::collections::vec_deque::VecDeque<@T, alloc::alloc::Global>, @T>}::from_iter"]
def VecDeque.from_iter {T I IntoIter : Type _}
    (inst : core.iter.traits.collect.IntoIterator I T IntoIter) (x : I) :
    Result (VecDeque T) := do
  let it ← inst.into_iter x
  let l ← VecDeque.iterToList inst.iteratorInst it []
  if l.length ≤ Usize.max then ok ⟨l⟩ else fail .panic

end alloc.collections.vec_deque

end Aeneas.Std
