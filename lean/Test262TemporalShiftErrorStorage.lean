import Test262TemporalShiftErrorWitness

/-!
Construct the receiver in the current heap, then retain a witness linking its exact internal value to the constructor input. Later allocations preserve both the slots and the prototype.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftError
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.ShiftError
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live)
open TemporalLex (take Reader word string Tokens)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open GeneratorMeta (key V)
open TemporalObserved (Handles Installed install critical critical_get)
variable {S : Type} {r : Realm} {f : Family} {w u t z : World S} {strict reject sub : Bool}
variable {a i j k h : ObjectId} {x y : Input} {b : Bag} {p : Program} {trial : Trial}
variable {v : Payload} {d : Duration} {es : List Event} {s : Text}
open TemporalBuiltin.Example (box owner)
open TemporalStringPrecision (Bound bound)
variable {e : Env} {q : World S} {n m : ObjectId}

/-- Retain the actual payload. A matching brand alone is not sufficient. -/
structure Held (e : Env) (x : Input) (w : World S) (j : ObjectId) : Prop where
  ready : Ready e.base w x.family j
  stored : ∀ v, x.evaluate = some v → w.internal j = some v

theorem Held.keep (old : Held e x w j) (ext : w.extendsHeap t) : Held e x t j := by
  have same := old.ready
  obtain ⟨_,_,_,_,present⟩ := same
  have keep := (ext.2 _ _ present).2
  exact ⟨old.ready.preserved ext,fun _ found => keep.trans (old.stored _ found)⟩

theorem make (e : Env) (w : World S) (ok : x.evaluate = some v) :
    ∃ j t, TemporalInvalid.New e.base w x j t ∧ Held e x t j ∧ w.extendsHeap t := by
  have good := TemporalConstruct.valid ok
  obtain ⟨j,t,run,made⟩ := World.created w e.base.prototype good.2.2.2
  have copy := made
  obtain ⟨alive,_,node,slot,_,_,ext⟩ := copy
  refine ⟨j,t,⟨v,ok,good,run,made⟩,⟨⟨v,slot,good.2.2.1,alive,?_⟩,?_⟩,ext⟩
  · rw [← good.2.2.1]; exact node
  · intro y hit
    rw [← Option.some.inj (ok.symm.trans hit)]
    exact slot

structure Defined (strict : Bool) (e : Env) (name : String) (x : Input) (w : World S)
    (j : ObjectId) (t : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap e.base.root e.base.ctor (.ctor x.family.name)
  built : TemporalInvalid.New e.base w x j t
  retained : Held e x t j
  binding : Bound strict name (.object j)
  ext : w.extendsHeap t

theorem defined (strict : Bool) (name : String) (ctx : Context e x.family w)
    (ok : Condition x trial reject) : ∃ j t, Defined strict e name x w j t := by
  obtain ⟨_,_,hit,_⟩ := ok.inputs
  obtain ⟨j,t,created,held,ext⟩ := make e w hit
  exact ⟨_,_,ctx.receiver strict,created,held,bound strict _ _,ext⟩

end JsProof.Test262.TemporalShiftError
