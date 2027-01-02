import JModelModuleGoalRead
import Test262DynamicOnce

/-!
The external dependency uses the global fixture grammar. Re-entry of
a Script as a Module scans the same bytes in both lexical goals. Each
parse must produce the same client, down to the expected counter value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.OnceRead
open Test262 Test262.DynamicOnce
open Flow (System Plan Runs)
variable {W Q R : Type} {sys : System W Q R} {s : W}
  {f : Modules.File} {k : Profile} {strict : Bool} {files : List Modules.File} {name : String}
  {p : Client}

def actions (name : String) (ts : Runtime.Tokens) : Option ModuleGlobal.Unit := do
  let code ← ModuleGlobal.Read.actions ts.length ts
  let u : ModuleGlobal.Unit := ⟨name,code⟩
  guard (u.project.code.all ModuleGlobal.unshadowed && Modules.admissible (ModuleLive.record u.project.code))
  return u

def external (f : Modules.File) : Plan W Q R ModuleGlobal.Unit :=
  if Modules.fileFormat f.name == some .javascript then
    GoalRead.readAs ModuleGlobal.Scan.tokenize (actions f.name) f.source
  else .blocked "invalid fixture extension"

theorem external_iff {u} :
    Runs sys (external f) s u s ↔ ModuleGlobal.Read.unit f = some u := by
  rw [external,ModuleGlobal.Read.unit]
  split
  next h =>
    rw [GoalRead.read_iff,and_iff_left rfl]
    simp only [guard,ite_eq_left h]
    rfl
  next h =>
    simp only [guard,ite_eq_right h]
    constructor <;> intro bad <;> cases bad

theorem script_iff {src} : Runs sys
    (GoalRead.readAs (Runtime.tokenize strict) (DynamicOnce.parse k) src) s p s ↔
    scriptSource strict k src = some p := by
  rw [GoalRead.read_iff,and_iff_left rfl]
  rfl

theorem module_iff {src} : Runs sys
    (GoalRead.readAs Modules.tokenizeModule (DynamicOnce.parse k) src) s p s ↔
    moduleSource k src = some p := by
  rw [GoalRead.read_iff,and_iff_left rfl]
  rfl

inductive Sources (sys : System W Q R) (s : W) :
    Profile → Bool → List Modules.File → String → Client → Prop where
  | dependency {mode : Bool} {root dep : Modules.File} {c : Client} :
      Runs sys (GoalRead.readAs (Runtime.tokenize mode) (DynamicOnce.parse .dependency) root.source) s c s →
      root.name ≠ dep.name →
      Runs sys (external dep) s ⟨dep.name,fixture c.property c.expected⟩ s →
      Sources sys s .dependency mode [root,dep] dep.name c
  | moduleSelf {mode : Bool} {root : Modules.File} {c : Client} :
      Runs sys (GoalRead.readAs Modules.tokenizeModule (DynamicOnce.parse .moduleSelf) root.source) s c s →
      Sources sys s .moduleSelf mode [root] root.name c
  | scriptSelf {mode : Bool} {root : Modules.File} {c : Client} :
      Runs sys (GoalRead.readAs (Runtime.tokenize mode) (DynamicOnce.parse .scriptSelf) root.source) s c s →
      Runs sys (GoalRead.readAs Modules.tokenizeModule (DynamicOnce.parse .scriptSelf) root.source) s c s →
      Sources sys s .scriptSelf mode [root] root.name c

theorem sources_iff : Sources sys s k strict files name p ↔ Parsed k strict files name p := by
  constructor
  · intro h
    cases h with
    | dependency a b c => exact .dependency (script_iff.mp a) b (external_iff.mp c)
    | moduleSelf a => exact .moduleSelf (module_iff.mp a)
    | scriptSelf a b => exact .scriptSelf (script_iff.mp a) (module_iff.mp b)
  · intro h
    cases h with
    | dependency a b c => exact .dependency (script_iff.mpr a) b (external_iff.mpr c)
    | moduleSelf a => exact .moduleSelf (module_iff.mpr a)
    | scriptSelf a b => exact .scriptSelf (script_iff.mpr a) (module_iff.mpr b)

end JsProof.JSCert.Registered.OnceRead
