import ObjectDeleteWalk
import ObjectEnumerateOrdinary

/-!
GetOwnPropertyNames materializes a fresh dense snapshot. The deletion
loop preserves that array and visits exactly the listed string keys. No
particular intrinsic extensions or descriptor order are assumed.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Deletion
open Values

namespace StrictLoop
open Enumerate (onlyNames)
variable {S : Type} {i j : ObjectId} {h t : Heap S} {o : Object}

theorem any_keys (node : h.node i = some o) (exceptKey : Text) (ks : List Key) :
    ∃ xs t, Walk i exceptKey h (ks.filterMap onlyNames) xs t := by
  induction ks generalizing h o with
  | nil => exact ⟨[],h,.nil⟩
  | cons k ks ih =>
    cases k with
    | symbol =>
      rw [List.filterMap_cons,onlyNames]
      exact ih node
    | string name =>
      obtain ⟨x,u,first⟩ := total node exceptKey name
      obtain ⟨_,next,_⟩ := first.next node
      obtain ⟨xs,t,tail⟩ := ih next
      rw [List.filterMap_cons,onlyNames]
      exact ⟨x::xs,t,.cons first tail⟩

def names (o : Object) := o.ownKeys.filterMap onlyNames

structure Checked (f : Arrays.Factory S) (ops : Compound.Property.Hooks S) (exceptKey : Text)
    (h : Heap S) (i : ObjectId) (o : Object) (j : ObjectId) (t : Heap S)
    (xs : List Observation) (u : Heap S) : Prop where
  listed : Enumerate.run (Enumerate.ordinary f ops.calls Assign.noBox) h .names (.object i) =
    some ⟨.normal j,t,[.effect (.keys i (.normal o.ownKeys)),.array (names o) j]⟩
  created : Enumerate.Created f h (names o) j t
  distinct : j ≠ i
  start : t.node i = some o
  visits : Walk i exceptKey t (names o) xs u
  trace : StrictLoop.run ops i exceptKey t (names o) = some (xs,u)

theorem checked (node : h.node i = some o) (small : (names o).length ≤ Arrays.maxLength)
    (f : Arrays.Factory S) (ops : Compound.Property.Hooks S) (exceptKey : Text) :
    ∃ j t xs u, Checked f ops exceptKey h i o j t xs u := by
  obtain ⟨j,t,packed⟩ := Enumerate.create_small f h small
  have made := Enumerate.created packed
  have found := made.preserves node
  have distinct : j ≠ i := by
    intro eq
    cases eq
    cases node.symm.trans made.fresh
  obtain ⟨xs,u,walk⟩ := any_keys found exceptKey o.ownKeys
  refine ⟨j,t,xs,u,?_,made,distinct,found,walk,walk.runs ops⟩
  rw [Enumerate.names node,Enumerate.observed]
  unfold names at packed
  rw [packed]
  rfl

variable {f : Arrays.Factory S} {ops : Compound.Property.Hooks S} {exceptKey : Text}
  {xs : List Observation} {u : Heap S}

theorem Checked.complete (ok : Checked f ops exceptKey h i o j t xs u) :
    xs.length = (names o).length ∧ u.node j = t.node j ∧
    (∃ obj, u.node i = some obj ∧ obj.own (.string exceptKey) = o.own (.string exceptKey)) ∧
    ∀ marker x, x ∈ xs → x.result marker ≠ some (.primitive (.flag false)) :=
  ⟨ok.visits.length,ok.visits.frame ok.distinct,ok.visits.preserved ok.start,fun s x _ =>
    never_false s x⟩

theorem Checked.unique {ys : List Observation} {v : Heap S}
    (one : Checked f ops exceptKey h i o j t xs u)
    (two : Checked f ops exceptKey h i o j t ys v) : xs = ys ∧ u = v := by
  cases Option.some.inj (one.trace.symm.trans two.trace)
  exact ⟨rfl,rfl⟩

def observation : List Observation → Nat → Option Observation
  | [],_ => none
  | x::_,0 => some x
  | _::xs,n+1 => observation xs n

theorem Walk.at_index {vs : List Value} (ok : Walk i exceptKey t vs xs u)
    (other : j ≠ i) {n : Nat} (lt : n < vs.length) :
    ∃ name x, ∃ a b : Heap S, Enumerate.element vs n = some (.primitive (.text name)) ∧
      observation xs n = some x ∧ Visit i exceptKey name a x b ∧ a.node j = t.node j := by
  induction ok generalizing n with
  | nil => exact False.elim (Nat.not_lt_zero n lt)
  | cons first _ ih =>
    cases n with
    | zero => exact ⟨_,_,_,_,rfl,rfl,first,rfl⟩
    | succ n =>
      obtain ⟨_,_,_,_,value,seen,visit,kept⟩ := ih (Nat.lt_of_succ_lt_succ lt)
      exact ⟨_,_,_,_,value,seen,visit,kept.trans (first.frame other)⟩

theorem Checked.index (ok : Checked f ops exceptKey h i o j t xs u)
    {n : Nat} (lt : n < (names o).length) (small : (names o).length ≤ Arrays.maxLength) :
    ∃ name x, ∃ a b : Heap S, ∃ obj, a.node j = some obj ∧
      obj.own (Assign.indexKey n) = some (.fresh (.primitive (.text name))) ∧
      observation xs n = some x ∧ Visit i exceptKey name a x b := by
  obtain ⟨name,x,a,b,elem,obs,visited,frame⟩ := ok.visits.at_index ok.distinct lt
  obtain ⟨obj,node,read⟩ := ok.created.index n (Nat.lt_of_lt_of_le lt small)
  rw [elem] at read
  exact ⟨name,x,a,b,obj,frame.trans node,read,obs,visited⟩

end StrictLoop

end JsProof.Objects.Deletion
