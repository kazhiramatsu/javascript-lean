import FlowTemporalFutureEntry
import FlowTemporalTextEntry

/-!
An accessor's ordinary lookup is determined by one search. A separating
interpretation of calls throws the function identity, distinguishing
absent entries and data properties from every possible getter. It is
used only in the proof of necessity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFutureComposition
open Objects Objects.Temporal TemporalFuture
open TemporalInvalid (Realm Ready text)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalFuture.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}


open TemporalTextComposition (pick pick_iff)
variable {field : Key} {gas : Nat} {d : Option Descriptor} {value : V}

def getterFunction : Option Descriptor → Option ObjectId
  | some (.accessor (some g) ..) => some g
  | _ => none

private def identityTag : Calls S := fun g _ _ h => (.throwValue (.object g),h)

private theorem found (hit : Read identityTag w.heap value d (.throwValue (.object j),w.heap)) :
    getterFunction d = some j := by
  cases hit
  rfl

private theorem reached (eq : getterFunction d = some j) (call : Calls S) :
    Read call w.heap value d (call j value [] w.heap) := by
  cases d with
  | none => cases eq
  | some desc =>
    cases desc with
    | data => cases eq
    | accessor g _ _ _ =>
      cases g with
      | none => cases eq
      | some i => cases eq; exact .getter

def getter (gas : Nat) (i : ObjectId) (field : Key) : Code S ObjectId :=
  .read fun w =>
    match search w.heap i field gas with
    | none => .blocked "getter lookup exhausted"
    | some hit => pick (getterFunction (hit.map Found.descriptor))

theorem getter_iff : Runs sys (getter gas i field) w j t ↔
    (∀ call, Get call w.heap i field (.object i) gas (call j (.object i) [] w.heap)) ∧ w = t := by
  rw [getter,Runs.read_iff]
  constructor
  · intro run
    cases step : search w.heap i field gas with
    | none => rw [step] at run; cases run
    | some hit =>
      rw [step] at run
      obtain ⟨eq,rfl⟩ := pick_iff.mp run
      exact ⟨fun call => ⟨hit,search_iff.mpr step,reached eq call⟩,rfl⟩
  · rintro ⟨get,rfl⟩
    obtain ⟨hit,lookup,read⟩ := get identityTag
    rw [lookup.run]
    exact pick_iff.mpr ⟨found read,rfl⟩

end JsProof.Test262.TemporalFutureComposition
