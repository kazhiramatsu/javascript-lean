import Test262JumpLet
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.JumpLet.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def trial (label body expected : String) :=
  "var count=0;" ++ label ++ "for(let x=0;x<3;){x++;" ++ body ++
  "}assert.sameValue(count," ++ expected ++ ",'count');"

def innerSource := "for(let y=0;y<2;){y++;count++;if(y==2)continue outer;}"

theorem restored_count :
    accepted (trial "" "count++;{let x='gone';continue;}" "3") = true := by kernel_rfl

theorem inner_early :
    accepted (trial "outer:" innerSource "6") = true := by kernel_rfl

theorem wrong_width :
    accepted (trial "outer:" innerSource "3") = false := by kernel_rfl

theorem wrong_label :
    accepted (trial "label:" innerSource "6") = false := by kernel_rfl

theorem labelled_newline :
    accepted (trial "label:" "count++;continue\nlabel;" "3") = false := by kernel_rfl

theorem restricted_postfix :
    accepted (trial "" "count\n++;continue;" "3") = false := by kernel_rfl

theorem bad_scope :
    accepted (trial "" "count++;let x='gone';continue;" "3") = false := by kernel_rfl

theorem missing_delimiter :
    accepted (trial "" "count++;{let x='gone';continue;" "3") = false := by kernel_rfl

theorem trailing_statements :
    accepted (trial "" "count++;continue;" "3" ++ "count++;") = false := by kernel_rfl

theorem too_large :
    check ⟨2^53,.two .within,2^54,[]⟩ = false := by kernel_rfl

theorem no_iterations :
    check ⟨0,.one .viaWhile,0,[]⟩ = true := by kernel_rfl

end JsProof.Test262.JumpLet.Tests

#print axioms JsProof.Test262.JumpLet.Frame
#print axioms JsProof.Test262.JumpLet.Frame.cell
#print axioms JsProof.Test262.JumpLet.Frame.bump
#print axioms JsProof.Test262.JumpLet.Frame.copy
#print axioms JsProof.Test262.JumpLet.Frame.next
#print axioms JsProof.Test262.JumpLet.initial
#print axioms JsProof.Test262.JumpLet.starts
#print axioms JsProof.Test262.JumpLet.written
#print axioms JsProof.Test262.JumpLet.copied
#print axioms JsProof.Test262.JumpLet.shadow
#print axioms JsProof.Test262.JumpLet.hide
#print axioms JsProof.Test262.JumpLet.advance
#print axioms JsProof.Test262.JumpLet.archive
#print axioms JsProof.Test262.JumpLet.retained_writes
#print axioms JsProof.Test262.JumpLet.retained
#print axioms JsProof.Test262.JumpLet.counts
#print axioms JsProof.Test262.JumpLet.Action
#print axioms JsProof.Test262.JumpLet.machine
#print axioms JsProof.Test262.JumpLet.Progress
#print axioms JsProof.Test262.JumpLet.progress_trace
#print axioms JsProof.Test262.JumpLet.ExactIncrement
#print axioms JsProof.Test262.JumpLet.successor
#print axioms JsProof.Test262.JumpLet.exact_prefix
#print axioms JsProof.Test262.JumpLet.Simple
#print axioms JsProof.Test262.JumpLet.Simple.labels
#print axioms JsProof.Test262.JumpLet.block
#print axioms JsProof.Test262.JumpLet.restored
#print axioms JsProof.Test262.JumpLet.post
#print axioms JsProof.Test262.JumpLet.always
#print axioms JsProof.Test262.JumpLet.crosses
#print axioms JsProof.Test262.JumpLet.Simple.action
#print axioms JsProof.Test262.JumpLet.simple
#print axioms JsProof.Test262.JumpLet.Nested
#print axioms JsProof.Test262.JumpLet.Nested.labels
#print axioms JsProof.Test262.JumpLet.numeric
#print axioms JsProof.Test262.JumpLet.branch
#print axioms JsProof.Test262.JumpLet.inside
#print axioms JsProof.Test262.JumpLet.inner
#print axioms JsProof.Test262.JumpLet.innerResult
#print axioms JsProof.Test262.JumpLet.ticks
#print axioms JsProof.Test262.JumpLet.enters
#print axioms JsProof.Test262.JumpLet.stopped
#print axioms JsProof.Test262.JumpLet.outward
#print axioms JsProof.Test262.JumpLet.inner_trace
#print axioms JsProof.Test262.JumpLet.local_count
#print axioms JsProof.Test262.JumpLet.resume
#print axioms JsProof.Test262.JumpLet.Nested.action
#print axioms JsProof.Test262.JumpLet.completes
#print axioms JsProof.Test262.JumpLet.scope
#print axioms JsProof.Test262.JumpLet.nested
#print axioms JsProof.Test262.JumpLet.Body
#print axioms JsProof.Test262.JumpLet.Body.width
#print axioms JsProof.Test262.JumpLet.Body.labels
#print axioms JsProof.Test262.JumpLet.Body.action
#print axioms JsProof.Test262.JumpLet.advances
#print axioms JsProof.Test262.JumpLet.Program
#print axioms JsProof.Test262.JumpLet.output
#print axioms JsProof.Test262.JumpLet.loop
#print axioms JsProof.Test262.JumpLet.final_state
#print axioms JsProof.Test262.JumpLet.Safe
#print axioms JsProof.Test262.JumpLet.certificate
#print axioms JsProof.Test262.JumpLet.full
#print axioms JsProof.Test262.JumpLet.compare
#print axioms JsProof.Test262.JumpLet.check
#print axioms JsProof.Test262.JumpLet.Observed
#print axioms JsProof.Test262.JumpLet.agrees
#print axioms JsProof.Test262.JumpLet.check_iff
#print axioms JsProof.Test262.JumpLet.wrong_count
#print axioms JsProof.Test262.JumpLet.lex
#print axioms JsProof.Test262.JumpLet.head
#print axioms JsProof.Test262.JumpLet.bump
#print axioms JsProof.Test262.JumpLet.named
#print axioms JsProof.Test262.JumpLet.innerBody
#print axioms JsProof.Test262.JumpLet.loopBody
#print axioms JsProof.Test262.JumpLet.parse
#print axioms JsProof.Test262.JumpLet.Pass
#print axioms JsProof.Test262.JumpLet.pass_both
#print axioms JsProof.Test262.JumpLet.replay
#print axioms JsProof.Test262.JumpLet.Tests.restored_count
#print axioms JsProof.Test262.JumpLet.Tests.inner_early
#print axioms JsProof.Test262.JumpLet.Tests.wrong_width
#print axioms JsProof.Test262.JumpLet.Tests.wrong_label
#print axioms JsProof.Test262.JumpLet.Tests.labelled_newline
#print axioms JsProof.Test262.JumpLet.Tests.restricted_postfix
#print axioms JsProof.Test262.JumpLet.Tests.bad_scope
#print axioms JsProof.Test262.JumpLet.Tests.missing_delimiter
#print axioms JsProof.Test262.JumpLet.Tests.trailing_statements
#print axioms JsProof.Test262.JumpLet.Tests.too_large
#print axioms JsProof.Test262.JumpLet.Tests.no_iterations
