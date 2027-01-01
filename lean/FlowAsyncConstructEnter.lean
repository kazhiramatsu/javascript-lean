import FlowGeneratorMetaCall
import FlowLinearIsolate
import Test262AsyncConstructCreate

/-!
Create the anonymous generator and its iterator in the projected
generator realm. The creation part returns a suspended frame without
running the body. Enter the body only on the first next call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncConstructComposition
open AsyncConstruct
open Values (Text Datum)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

open GeneratorMeta (Frame)
abbrev Heap := GeneratorMeta.World
abbrev Body := GeneratorMeta.Code

def frame (code : Body) (inputs : List Datum) : Code Heap Frame :=
  (GeneratorMetaComposition.generator "anonymous" code).bind fun id =>
    (GeneratorMetaComposition.invoke id none inputs).bind fun
      | .object obj => .read fun t => match t.role obj with
        | .iterator (.start stored) => .done stored
        | _ => .blocked "not suspended at entry"
      | _ => .blocked "missing iterator object"

theorem frame_eq (code inputs) :
    effect (frame code inputs) literal.2 = activate code inputs := by
  rw [frame,Flow.Linear.sequence,GeneratorMetaComposition.generator_eq,activate]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,GeneratorMetaComposition.invoke_eq]
  generalize literal.2.generator "anonymous" code = creation
  rcases creation with ⟨fn,h⟩
  rcases h.apply fn none inputs with _|⟨v,t⟩
  · rfl
  cases v with
  | object obj =>
    dsimp only [Bind.bind,Option.bind]
    rw [effect]
    cases t.role obj with
    | iterator phase => cases phase <;> rfl
    | _ => rfl
  | _ => rfl

theorem suspended_at_start (code inputs) (valid : supported code.body = true) :
    ∃ t, Runs machine (frame code inputs) literal.2 ⟨code,none,inputs⟩ t ∧
      t.role 16 = .iterator (.start ⟨code,none,inputs⟩) := by
  obtain ⟨t,run,_,_,_,_,stored⟩ := suspended code inputs valid
  exact ⟨t,by rw [Flow.Linear.runs_iff,frame_eq]; exact run,stored⟩

def first (code : Body) (inputs : List Datum) : Code Heap First :=
  (frame code inputs).bind fun stored =>
    (GeneratorMetaComposition.body stored).bind fun
      | none => .done .complete
      | some (.primitive v) => .done (.produce v)
      | _ => .blocked "non-scalar yield"

theorem first_eq (code inputs) :
    (effect (first code inputs) literal.2).map Prod.fst = firstStep code inputs := by
  rw [first,Flow.Linear.sequence,frame_eq,firstStep]
  rcases activate code inputs with _|⟨stored,h⟩
  · rfl
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,GeneratorMetaComposition.body_eq]
  rcases GeneratorMeta.runBody h stored with _|⟨_|v,t⟩
  · rfl
  · rfl
  · cases v <;> rfl

end JsProof.Test262.AsyncConstructComposition
