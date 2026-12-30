import Test262TemporalOverflowReadOptions
import Test262IteratorMutateWrites
import Test262Reflexivity

/-!
The dense log projection runs splice with a single zero argument. ArraySpeciesCreate allocates a distinct result. Its contents are discarded and the original array keeps its identity and an empty descriptor list apart from length.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflowRead
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open TemporalInvalid (Realm Site Ready Live)
open TemporalDefault (Expect)
open TemporalLex (take Reader word string family arrow)
open TemporalTypes (TypeErrorInfo Global Fault Caught Clean Stored)
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i d a : ObjectId}
variable {f : Family} {s : Text} {b : Bag} {p : Program} {x : Series} {v : ISO.Reading}
variable {keys : List Field} {events : List Event} {opt : Setup}

open Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open IteratorMutate (edit)

def dense (es : List Event) : Object :=
  IteratorCells.literal (es.map fun e => some (.text e.label))

def heap (es : List Event) : Memory := IteratorCells.direct
  (.array (es.map fun e => some (.text e.label)))

def clear : ArrayUpdate.Request := ⟨.cut .splice,.object source,[ArrayFrom.index 0]⟩

def reset (es : List Event) : Bool :=
  match ArrayUpdate.invoke edit (heap es) clear 32 with
  | some (.normal (.object j),t) =>
    decide ((heap es).node j = none ∧ j ≠ source ∧ t.node source = some (dense []))
  | _ => false

structure Reset (es : List Event) : Prop where
  initial : (heap es).node source = some (dense es)
  writes : ∃ j t n, (heap es).node j = none ∧ j ≠ source ∧
    ArrayUpdate.Executes edit (heap es) clear (.normal (.object j),t) n ∧
    t.node source = some (dense [])

theorem reset_ok {es} (ok : reset es = true) : Reset es := by
  unfold reset at ok
  split at ok
  · rename_i j t ran
    obtain ⟨fresh,diff,done⟩ := of_decide_eq_true ok
    obtain ⟨_,exec,_⟩ := ArrayUpdate.invoke_iff.mp ran
    exact ⟨rfl,_,_,_,fresh,diff,exec,done⟩
  · cases ok

def scriptLog (keys : List Field) :=
  keys.flatMap fun k => observe k (.text (value k))

theorem Taking.ordering (proof : Taking b keys events) : events = scriptLog keys := by
  induction proof with
  | done => rfl
  | next _ eq _ _ _ ih =>
    rw [eq,ih]
    rfl

theorem empty_reset : Reset [] := reset_ok (by kernel_rfl)

theorem short_reset : Reset (scriptLog [.overflow]) := reset_ok (by kernel_rfl)

theorem zoned_reset : Reset (scriptLog [.disambiguation,.offset,.overflow]) :=
  reset_ok (by kernel_rfl)

theorem Taking.reset (proof : Taking b (order f) events) : Reset events := by
  rw [proof.ordering]
  unfold order Constrain.keys
  split
  · exact zoned_reset
  · exact short_reset

end JsProof.Test262.TemporalOverflowRead
