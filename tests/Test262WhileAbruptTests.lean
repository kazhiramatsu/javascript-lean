import Test262WhileAbrupt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.WhileAbrupt.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def fail := "throw new Test262Error('failed');"

def xTrial (sym : String) :=
  "try{while(x" ++ sym ++ "7){var x='saved';abaracadabara;}" ++ fail ++
  "}catch(e){if(e instanceof Test262Error)throw e;}" ++
  "if(x!=='saved'){" ++ fail ++ "}"

theorem saved : accepted (xTrial "!=") = true := by kernel_rfl

theorem operators : accepted (xTrial "!==") = false := by kernel_rfl

def before (n caught : String) :=
  "try{while((function(){throw " ++ n ++ "})())__in__while=1;" ++ fail ++
  "}catch(e){if(e!==" ++ caught ++ "){throw new Test262Error('fail'+e);}}" ++
  "if(typeof __in__while!=='undefined'){" ++ fail ++ "}"

theorem caught : accepted (before "5" "5") = true := by kernel_rfl

theorem wrong : accepted (before "3" "2") = false := by kernel_rfl

theorem restricted : accepted (before "\n5" "5") = false := by kernel_rfl

theorem extra : accepted (before "4" "4" ++ "x++;") = false := by kernel_rfl

def carried (test : String) :=
  "var __in__do__before__break,__in__do__after__break;while(" ++ test ++
  "){__in__do__before__break='kept';break;__in__do__after__break=2;}" ++
  "if(__in__do__before__break!=='kept'){" ++ fail ++ "}" ++
  "if(typeof __in__do__after__break!=='undefined'){" ++ fail ++ "}"

theorem kept : accepted (carried "0===0") = true := by kernel_rfl

theorem noBreak : accepted (carried "0===null") = false := by kernel_rfl

end JsProof.Test262.WhileAbrupt.Tests

#print axioms JsProof.Test262.WhileAbrupt.Store
#print axioms JsProof.Test262.WhileAbrupt.reference
#print axioms JsProof.Test262.WhileAbrupt.sentinel
#print axioms JsProof.Test262.WhileAbrupt.first
#print axioms JsProof.Test262.WhileAbrupt.second
#print axioms JsProof.Test262.WhileAbrupt.read
#print axioms JsProof.Test262.WhileAbrupt.invoked
#print axioms JsProof.Test262.WhileAbrupt.Command
#print axioms JsProof.Test262.WhileAbrupt.next
#print axioms JsProof.Test262.WhileAbrupt.assignment
#print axioms JsProof.Test262.WhileAbrupt.declaration
#print axioms JsProof.Test262.WhileAbrupt.tailWrite
#print axioms JsProof.Test262.WhileAbrupt.unknown
#print axioms JsProof.Test262.WhileAbrupt.stop
#print axioms JsProof.Test262.WhileAbrupt.breaking
#print axioms JsProof.Test262.WhileAbrupt.skipped
#print axioms JsProof.Test262.WhileAbrupt.retained
#print axioms JsProof.Test262.WhileAbrupt.missing
#print axioms JsProof.Test262.WhileAbrupt.immediate
#print axioms JsProof.Test262.WhileAbrupt.truth
#print axioms JsProof.Test262.WhileAbrupt.same
#print axioms JsProof.Test262.WhileAbrupt.equal
#print axioms JsProof.Test262.WhileAbrupt.different
#print axioms JsProof.Test262.WhileAbrupt.literal
#print axioms JsProof.Test262.WhileAbrupt.missing_after
#print axioms JsProof.Test262.WhileAbrupt.before_every_body
#print axioms JsProof.Test262.WhileAbrupt.body_exception
#print axioms JsProof.Test262.WhileAbrupt.hoisted
#print axioms JsProof.Test262.WhileAbrupt.post_break
#print axioms JsProof.Test262.WhileAbrupt.pre_break
#print axioms JsProof.Test262.WhileAbrupt.Handler
#print axioms JsProof.Test262.WhileAbrupt.catches
#print axioms JsProof.Test262.WhileAbrupt.afterTry
#print axioms JsProof.Test262.WhileAbrupt.preserved
#print axioms JsProof.Test262.WhileAbrupt.success_sentinel
#print axioms JsProof.Test262.WhileAbrupt.catch_reference
#print axioms JsProof.Test262.WhileAbrupt.catch_number
#print axioms JsProof.Test262.WhileAbrupt.typeName
#print axioms JsProof.Test262.WhileAbrupt.unbound_or_undefined
#print axioms JsProof.Test262.WhileAbrupt.Program
#print axioms JsProof.Test262.WhileAbrupt.Program.order
#print axioms JsProof.Test262.WhileAbrupt.Program.start
#print axioms JsProof.Test262.WhileAbrupt.Program.code
#print axioms JsProof.Test262.WhileAbrupt.Program.Dead
#print axioms JsProof.Test262.WhileAbrupt.Program.never_called
#print axioms JsProof.Test262.WhileAbrupt.matched
#print axioms JsProof.Test262.WhileAbrupt.Matched
#print axioms JsProof.Test262.WhileAbrupt.matched_iff
#print axioms JsProof.Test262.WhileAbrupt.refCheck
#print axioms JsProof.Test262.WhileAbrupt.RefCheck
#print axioms JsProof.Test262.WhileAbrupt.post
#print axioms JsProof.Test262.WhileAbrupt.Post
#print axioms JsProof.Test262.WhileAbrupt.post_iff
#print axioms JsProof.Test262.WhileAbrupt.check
#print axioms JsProof.Test262.WhileAbrupt.Observed
#print axioms JsProof.Test262.WhileAbrupt.check_iff
#print axioms JsProof.Test262.WhileAbrupt.after_break
#print axioms JsProof.Test262.WhileAbrupt.piece
#print axioms JsProof.Test262.WhileAbrupt.scan
#print axioms JsProof.Test262.WhileAbrupt.lex
#print axioms JsProof.Test262.WhileAbrupt.write
#print axioms JsProof.Test262.WhileAbrupt.compare
#print axioms JsProof.Test262.WhileAbrupt.catchStart
#print axioms JsProof.Test262.WhileAbrupt.catchRef
#print axioms JsProof.Test262.WhileAbrupt.absent
#print axioms JsProof.Test262.WhileAbrupt.thrown
#print axioms JsProof.Test262.WhileAbrupt.throwingBody
#print axioms JsProof.Test262.WhileAbrupt.exception
#print axioms JsProof.Test262.WhileAbrupt.beforeName
#print axioms JsProof.Test262.WhileAbrupt.afterName
#print axioms JsProof.Test262.WhileAbrupt.jumpBody
#print axioms JsProof.Test262.WhileAbrupt.equality
#print axioms JsProof.Test262.WhileAbrupt.jump
#print axioms JsProof.Test262.WhileAbrupt.parse
#print axioms JsProof.Test262.WhileAbrupt.Pass
#print axioms JsProof.Test262.WhileAbrupt.pass_both
#print axioms JsProof.Test262.WhileAbrupt.replay
#print axioms JsProof.Test262.WhileAbrupt.Tests.saved
#print axioms JsProof.Test262.WhileAbrupt.Tests.operators
#print axioms JsProof.Test262.WhileAbrupt.Tests.caught
#print axioms JsProof.Test262.WhileAbrupt.Tests.wrong
#print axioms JsProof.Test262.WhileAbrupt.Tests.restricted
#print axioms JsProof.Test262.WhileAbrupt.Tests.extra
#print axioms JsProof.Test262.WhileAbrupt.Tests.kept
#print axioms JsProof.Test262.WhileAbrupt.Tests.noBreak
