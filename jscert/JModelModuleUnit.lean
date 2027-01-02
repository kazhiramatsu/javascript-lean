import JModelModuleRead
import FlowModuleLiveFile

/-!
Project a supplied source-text dependency using precisely the scanner
budget and the admissibility test of Parse.one. The importing client
can use its own relational source grammar with existential fuel.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleUnit
open Test262
open Flow (Plan Runs System)

variable {Q R W : Type} {sys : System W Q R} {s t : W}
  {f : Modules.File} {u : ModuleLive.UnitSource}

def parse (name : String) (ts : Runtime.Tokens) : Option ModuleLive.UnitSource := do
  let code ← ModuleLive.Parse.read ts.length ts
  guard (Modules.admissible (ModuleLive.record code))
  return ⟨name,code⟩

def source (f : Modules.File) : Plan W Q R ModuleLive.UnitSource :=
  if Modules.fileFormat f.name == some .javascript then
    decode (ModuleRead.scan ((bytes f.source).length+1)) (parse f.name) f.source
  else .blocked "not a JavaScript module"

theorem source_iff :
    Runs sys (source f) s u t ↔ ModuleLive.Parse.one f = some u ∧ s = t := by
  rw [source,ModuleLive.Parse.one]
  split
  next h =>
    rw [decode_iff]
    simp only [guard,ite_eq_left h,ModuleRead.scan]
    cases scan : Modules.tokenizeModule f.source with
    | none =>
      change Runtime.Lex.scan false ((bytes f.source).length+1) true (bytes f.source) = none at scan
      rw [scan]
      constructor
      · rintro ⟨_,h,_⟩; cases h
      · rintro ⟨h,_⟩; cases h
    | some ts =>
      change Runtime.Lex.scan false ((bytes f.source).length+1) true (bytes f.source) = some ts at scan
      rw [scan]
      change (∃ k, (.ok ts : JsProof.Result Runtime.Tokens) = .ok k ∧ parse f.name k = some u ∧
        s = t) ↔ parse f.name ts = some u ∧ s = t
      constructor
      · rintro ⟨k,equal,parsed,eq⟩; cases equal; exact ⟨parsed,eq⟩
      · intro h; exact ⟨ts,rfl,h⟩
  next no =>
    constructor
    · intro h; cases h
    · rintro ⟨h,_⟩
      rw [guard,ite_eq_right no] at h
      cases h

end JsProof.JSCert.Registered.ModuleUnit
