import Test262LexicalSwitch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.LexicalSwitch.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


theorem mismatch : accepted "switch(false){case true: const x=7;}" = true := by kernel_rfl
theorem early : accepted "switch(false){case true: const x;}" = false := by kernel_rfl
theorem omitted : accepted "switch(false){default:let x}" = true := by kernel_rfl
theorem shadow : accepted "switch(true){case true:let x;let x;}" = false := by kernel_rfl
theorem more : accepted "switch(true){case true:let x;}x" = false := by kernel_rfl
theorem no_side_effects : accepted "switch(true){default:const x=f()}" = false := by kernel_rfl

def skip : Program := ⟨false,some true,⟨true,some 7⟩⟩
def declared : Program := ⟨true,none,⟨false,none⟩⟩

theorem uninitialized :
    LexicalInit.lookup 4 (after skip 4 []) = some ⟨true,.tdz⟩ := by kernel_rfl

theorem initialized :
    LexicalInit.lookup 4 (after declared 4 []) = some ⟨false,.initialized .undef⟩ := by kernel_rfl

theorem strict_completion :
    (run declared 4 [] []).map (fun r => r.outcome.fill (ForOf.Lexical.num 9)) =
      some (.normal (some .undef)) := by kernel_rfl

end JsProof.Test262.LexicalSwitch.Tests

#print axioms JsProof.Test262.LexicalSwitch.Decl
#print axioms JsProof.Test262.LexicalSwitch.Decl.valid
#print axioms JsProof.Test262.LexicalSwitch.Decl.value
#print axioms JsProof.Test262.LexicalSwitch.Program
#print axioms JsProof.Test262.LexicalSwitch.Program.start
#print axioms JsProof.Test262.LexicalSwitch.Program.scope
#print axioms JsProof.Test262.LexicalSwitch.Program.clauses
#print axioms JsProof.Test262.LexicalSwitch.selected
#print axioms JsProof.Test262.LexicalSwitch.selector
#print axioms JsProof.Test262.LexicalSwitch.body
#print axioms JsProof.Test262.LexicalSwitch.entered
#print axioms JsProof.Test262.LexicalSwitch.after
#print axioms JsProof.Test262.LexicalSwitch.declaration
#print axioms JsProof.Test262.LexicalSwitch.selected_iff
#print axioms JsProof.Test262.LexicalSwitch.dispatch
#print axioms JsProof.Test262.LexicalSwitch.executed
#print axioms JsProof.Test262.LexicalSwitch.Result
#print axioms JsProof.Test262.LexicalSwitch.run
#print axioms JsProof.Test262.LexicalSwitch.run_exact
#print axioms JsProof.Test262.LexicalSwitch.before
#print axioms JsProof.Test262.LexicalSwitch.after_read
#print axioms JsProof.Test262.LexicalSwitch.after_write
#print axioms JsProof.Test262.LexicalSwitch.preserved
#print axioms JsProof.Test262.LexicalSwitch.carry
#print axioms JsProof.Test262.LexicalSwitch.Scenario
#print axioms JsProof.Test262.LexicalSwitch.scenario
#print axioms JsProof.Test262.LexicalSwitch.check
#print axioms JsProof.Test262.LexicalSwitch.Observed
#print axioms JsProof.Test262.LexicalSwitch.check_iff
#print axioms JsProof.Test262.LexicalSwitch.lex
#print axioms JsProof.Test262.LexicalSwitch.flag
#print axioms JsProof.Test262.LexicalSwitch.selectLabel
#print axioms JsProof.Test262.LexicalSwitch.readDecl
#print axioms JsProof.Test262.LexicalSwitch.parse
#print axioms JsProof.Test262.LexicalSwitch.Pass
#print axioms JsProof.Test262.LexicalSwitch.pass_both
#print axioms JsProof.Test262.LexicalSwitch.replay
#print axioms JsProof.Test262.LexicalSwitch.Tests.mismatch
#print axioms JsProof.Test262.LexicalSwitch.Tests.early
#print axioms JsProof.Test262.LexicalSwitch.Tests.omitted
#print axioms JsProof.Test262.LexicalSwitch.Tests.shadow
#print axioms JsProof.Test262.LexicalSwitch.Tests.more
#print axioms JsProof.Test262.LexicalSwitch.Tests.no_side_effects
#print axioms JsProof.Test262.LexicalSwitch.Tests.uninitialized
#print axioms JsProof.Test262.LexicalSwitch.Tests.initialized
#print axioms JsProof.Test262.LexicalSwitch.Tests.strict_completion
