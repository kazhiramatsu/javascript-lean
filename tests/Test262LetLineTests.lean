import Test262LetLine
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.LetLine.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


example : accepted "if(false) let /*\n*/ x = 3;" = true := by kernel_rfl
example : accepted "if (false) {L: let\nx = 42;}" = true := by kernel_rfl

example : accepted "if(false) let\n{}" = true := by kernel_rfl
example : accepted "if(false){L: let /*\r\n*/ {}}" = true := by kernel_rfl
example : accepted "if(false) let /* same */ x=3;" = false := by kernel_rfl
example : accepted "if(false) let{}" = false := by kernel_rfl
example : accepted "if(false) let\n[x]=0;" = false := by kernel_rfl
example : accepted "if(false) let\n(x=3);" = false := by kernel_rfl
example : accepted "if(false){L: let\nx=3;" = false := by kernel_rfl
example : accepted "if(false){L: let\nx=3;} else {}" = false := by kernel_rfl
example : accepted "if(true) let\nx=3;" = false := by kernel_rfl
example : accepted "'use strict'; if(false) let\nx=3;" = false := by kernel_rfl
example : expected ⟨false,.write 9⟩ =
    (GeneratorMeta.num 9,some (.data (GeneratorMeta.num 9) true true true),none) := rfl
example : expected ⟨true,.write 9⟩ = (.undef,none,none) := rfl
example : TryFlow.closeLabel "outer" (.stop (some "inner") (some 1)) =
    .stop (some "inner") (some 1) := by kernel_rfl
example : TryFlow.closeLabel "here" (.stop (some "here") (none : Option Nat)) =
    .normal none := by kernel_rfl
example : TryFlow.closeLabel "here" (.next (some "here") (some 2)) =
    .next (some "here") (some 2) := by kernel_rfl

end JsProof.Test262.LetLine.Tests

#print axioms JsProof.Test262.TryFlow.closeLabel
#print axioms JsProof.Test262.TryFlow.ClosedLabel
#print axioms JsProof.Test262.TryFlow.closeLabel_iff
#print axioms JsProof.Test262.TryFlow.LabelledAction
#print axioms JsProof.Test262.TryFlow.withLabel
#print axioms JsProof.Test262.TryFlow.labelled_iff
#print axioms JsProof.Test262.TryFlow.break_closed
#print axioms JsProof.Test262.TryFlow.continuing
#print axioms JsProof.Test262.LetLine.Action
#print axioms JsProof.Test262.LetLine.Outcome
#print axioms JsProof.Test262.LetLine.statement
#print axioms JsProof.Test262.LetLine.getLet
#print axioms JsProof.Test262.LetLine.labelled
#print axioms JsProof.Test262.LetLine.assign
#print axioms JsProof.Test262.LetLine.put
#print axioms JsProof.Test262.LetLine.assignment_iff
#print axioms JsProof.Test262.LetLine.discarded_read
#print axioms JsProof.Test262.LetLine.follow
#print axioms JsProof.Test262.LetLine.guardFalse
#print axioms JsProof.Test262.LetLine.skipped
#print axioms JsProof.Test262.LetLine.outside
#print axioms JsProof.Test262.LetLine.Rest
#print axioms JsProof.Test262.LetLine.Rest.act
#print axioms JsProof.Test262.LetLine.Program
#print axioms JsProof.Test262.LetLine.Program.act
#print axioms JsProof.Test262.LetLine.inside
#print axioms JsProof.Test262.LetLine.outside_write
#print axioms JsProof.Test262.LetLine.Snapshot
#print axioms JsProof.Test262.LetLine.snapshot
#print axioms JsProof.Test262.LetLine.expected
#print axioms JsProof.Test262.LetLine.collect
#print axioms JsProof.Test262.LetLine.check
#print axioms JsProof.Test262.LetLine.Observed
#print axioms JsProof.Test262.LetLine.collect_iff
#print axioms JsProof.Test262.LetLine.check_iff
#print axioms JsProof.Test262.LetLine.reached
#print axioms JsProof.Test262.LetLine.ignored
#print axioms JsProof.Test262.LetLine.lex
#print axioms JsProof.Test262.LetLine.afterLet
#print axioms JsProof.Test262.LetLine.inserted
#print axioms JsProof.Test262.LetLine.before
#print axioms JsProof.Test262.LetLine.rest
#print axioms JsProof.Test262.LetLine.parse
#print axioms JsProof.Test262.LetLine.boundary
#print axioms JsProof.Test262.LetLine.selected
#print axioms JsProof.Test262.LetLine.Pass
#print axioms JsProof.Test262.LetLine.pass_sloppy
#print axioms JsProof.Test262.LetLine.replay
#print axioms JsProof.Test262.LetLine.no_strict
