import Test262TemporalTypes
import ObjectTemporalNumberObserver

/-!
Override one computed property after copying an ordinary literal.
The getter of the observer is on the value object. Reading the data
property on the argument itself is silent.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalInfinity
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Live Ready)
open TemporalTypes (Part Bag Clean)
open GeneratorMeta (V key ascii)
open Values (Text Number)

variable {S : Type} {r : Realm} {w t : World S} {i : ObjectId} {k : Part} {xs : Bag}
  {v : V} {ks : List Part}

inductive Sign where
  | pos | neg
  deriving DecidableEq, Repr, Lean.ToExpr

def Sign.number : Sign → Number
  | .pos => .posInfinity
  | .neg => .negInfinity

theorem Sign.notFinite (s : Sign) : s.number.finiteUnits = none := by cases s <;> rfl

def entry (r : Realm) (xs : Bag) (k : Part) (v : V) : Object :=
  (TemporalTypes.build r xs).put k.key (.fresh v)

structure Holds (r : Realm) (w : World S) (i : ObjectId) (xs : Bag) (k : Part) (v : V) : Prop where
  node : w.heap.node i = some (entry r xs k v)
  blank : w.internal i = none

theorem Holds.preserved (h : Holds r w i xs k v) (e : w.extendsHeap t) : Holds r t i xs k v :=
  ⟨(e.2 _ _ h.node).1,(e.2 _ _ h.node).2.trans h.blank⟩

def Read (w : World S) (i : ObjectId) (k : Part) (v : V) :=
  ∀ call, Get call w.heap i k.key (.object i) 2 (.normal v,w.heap)

theorem Holds.same (h : Holds r w i xs k v) : Read w i k v :=
  fun _ => ⟨_,Search.own h.node (Object.own_put _ _ _),Objects.Read.data⟩

theorem Holds.other (h : Holds r w i xs k v) (clean : Clean r w) {j : Part} (ne : j ≠ k) :
    TemporalTypes.Seen w i j (TemporalTypes.lookup j xs) := by
  intro call
  have own : (entry r xs k v).own j.key = (TemporalTypes.lookup j xs).map TemporalTypes.Atom.data := by
    rw [entry,Object.own_put_other _ (TemporalTypes.apart ne),TemporalTypes.owns]
  cases hit : TemporalTypes.lookup j xs with
  | some value =>
    rw [hit] at own
    exact ⟨_,Search.own h.node own,Objects.Read.data⟩
  | none =>
    rw [hit] at own
    obtain ⟨_,parent,root,no⟩ := clean
    have base : (entry r xs k v).prototype = some r.objectProto := TemporalTypes.parent r xs
    exact ⟨_,Search.parent h.node own base (.missing parent (no j) root),Objects.Read.absent⟩

def reaches (xs : Bag) (k : Part) : List Part → Bool
  | [] => false
  | j::js =>
    if j = k then TemporalTypes.numberKey j
    else decide (TemporalTypes.convert j (TemporalTypes.lookup j xs) = some .proceed) && reaches xs k js

inductive Fetch (w : World S) (i : ObjectId) (xs : Bag) (k : Part) (v : V) :
    List Part → Prop where
  | last {js} : Read w i k v → TemporalTypes.numberKey k = true → Fetch w i xs k v (k::js)
  | next {j js} : j ≠ k → TemporalTypes.Seen w i j (TemporalTypes.lookup j xs) →
      TemporalTypes.Result j (TemporalTypes.lookup j xs) .proceed →
      Fetch w i xs k v js → Fetch w i xs k v (j::js)

theorem fetch (h : Holds r w i xs k v) (clean : Clean r w) (ok : reaches xs k ks = true) :
    Fetch w i xs k v ks := by
  induction ks with
  | nil => cases ok
  | cons j js ih =>
    rw [reaches] at ok
    split at ok
    · next eq => subst j; exact .last h.same ok
    · next ne =>
      rw [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact .next ne (h.other clean ne) (TemporalTypes.converted ok.1) (ih ok.2)

end JsProof.Test262.TemporalInfinity
