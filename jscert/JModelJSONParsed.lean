import JModelJSONShift
import JModelModuleJSONRead
import Test262JSONDirectCall

/-!
Interpretation follows complete grammar validation. A scalar reads a single
token with a trimmed suffix and the decimal rounding relation, including
its original precision latitude. A container reads a byte source with
exactly the required code units into a fresh heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONParsed
open Test262 JSONGrammar Values
open AsyncMachine (Ends)
open GeneratorMeta (V Store ascii)
open ModuleJSON.Data (initial)

inductive Produced (xs : Text) : V → Store → Prop where
  | atom (read : Ends JSONShift.scan xs (.scalar a) left)
      (last : trim left = []) (eval : Evaluated a d) :
      Produced xs (.primitive d) initial
  | container (spelling : ascii src = xs)
      (build : Ends (ModuleJSONRead.data src) initial v h) : Produced xs v h

theorem produced {xs v h} : Produced xs v h ↔ Meaning xs v h := by
  constructor
  · intro h
    cases h with
    | atom r s e => exact .atom (JSONShift.scanned.mp r) s e
    | container spelling build =>
      obtain ⟨_,first,rest⟩ := ModuleJSONRead.data_iff.mp (AsyncMachine.relation.mp build)
      exact .container ⟨_,_,spelling,first,rest⟩
  · intro h
    cases h with
    | atom r s e => exact .atom (JSONShift.scanned.mpr r) s e
    | container heap =>
      obtain ⟨_,_,spelling,first,rest⟩ := heap
      exact .container spelling
        (AsyncMachine.relation.mpr (ModuleJSONRead.data_iff.mpr ⟨_,first,rest⟩))

inductive Parsed (xs : Text) : JSONGrammar.Result → Prop where
  | normal (ok : JSONShift.Validated xs) (result : Produced xs v h) : Parsed xs (.normal v h)
  | bad (invalid : ¬ JSONShift.Validated xs) : Parsed xs .syntaxError

theorem parsed {xs out} : Parsed xs out ↔ JSONGrammar.Parsed xs out := by
  constructor
  · intro h
    cases h with
    | normal ok result => exact .normal (JSONShift.validated.mp ok) (produced.mp result)
    | bad no => exact .invalid (fun h => no (JSONShift.validated.mpr h))
  · intro h
    cases h with
    | normal ok result => exact .normal (JSONShift.validated.mpr ok) (produced.mpr result)
    | invalid no => exact .bad (fun h => no (JSONShift.validated.mp h))

theorem no_mistake {xs v h} (created : Parsed xs (.normal v h)) :
    ¬ Parsed xs .syntaxError := by
  cases created with
  | normal ok _ => intro bad; cases bad with | bad no => exact no ok

theorem from_check {xs out} (run : parseText xs = some out) : Parsed xs out :=
  parsed.mpr (parsed_text run)

end JsProof.JSCert.Registered.JSONParsed
