import JModelPipeline
import Test262ModuleJSONGraph

/-!
Use the JavaScript scanner for client modules and the JSON value reader
for a data file. Both include trailing-input checks. A JSON allocation
starts in the preceding heap and exposes its new heap to the caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleJSONRead

open Test262 Test262.ModuleJSON
open GeneratorMeta (Store V)
open Flow (Plan Runs System)

variable {W Q R : Type} {sys : System W Q R} {s t : W}
  {mode : ModuleJSON.Mode} {f : Modules.File} {p : ModuleJSON.Program}

def grammar (mode : ModuleJSON.Mode) (name : String) (ts : ModuleJSON.Tokens) :
    Option ModuleJSON.Program := do
  let (us,t) ← Read.imports (ts.length+1) ts
  let (xs,cb) ← Read.body mode t.length t
  let p := ModuleJSON.Program.mk name us xs cb
  guard (Modules.admissible p.record)
  return p

def source (mode : ModuleJSON.Mode) (f : Modules.File) : Plan W Q R ModuleJSON.Program :=
  if Modules.fileFormat f.name = some .javascript then
    decode ObjectBox.lexAll (grammar mode f.name) f.source
  else .blocked "expected a JavaScript module"

theorem source_iff :
    Runs sys (source mode f) s p t ↔ Read.program mode f = some p ∧ s = t := by
  unfold source Read.program
  by_cases format : Modules.fileFormat f.name = some .javascript
  · rw [ite_eq_left format,decode_iff]
    simp only [format,decide_true,guard,ite_true]
    cases h : ObjectBox.lexAll f.source with
    | error why =>
      constructor
      · rintro ⟨ts,bad,_⟩; contradiction
      · rintro ⟨bad,_⟩; cases bad
    | ok ts =>
      change (∃ k, (.ok ts : JsProof.Result ModuleJSON.Tokens) = .ok k ∧ grammar mode f.name k = some p ∧ s = t) ↔
        grammar mode f.name ts = some p ∧ s = t
      constructor
      · rintro ⟨k,equal,parsed,eq⟩; cases equal; exact ⟨parsed,eq⟩
      · intro h; exact ⟨ts,rfl,h⟩
  · rw [ite_eq_right format]
    constructor
    · intro h; cases h
    · rintro ⟨bad,_⟩
      obtain ⟨_,attempt,_⟩ := Objects.Assign.bind_some_iff.mp bad
      exact False.elim (format (of_decide_eq_true (acceptedGuard attempt)))

def data (text : String) : Plan Store Q R V :=
  .action (fun h => Data.parse h text) "invalid JSON module"

theorem data_iff {m : System Store Q R} {str : String} {h u : Store} {v : V} :
    Runs m (data str) h v u ↔
    ∃ tail, Data.read (str.utf8ByteSize+1) h (bytes str) = some (v,u,tail) ∧
      Data.trim tail = [] := by
  rw [data,Runs.action_iff]
  refine ⟨Data.consumed,?_⟩
  rintro ⟨tail,parsed,done⟩
  rw [Data.parse,parsed]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [done]
  rfl

end JsProof.JSCert.Registered.ModuleJSONRead
