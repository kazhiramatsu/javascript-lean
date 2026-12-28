import Test262AsyncOptionalAwait
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.OptionalAwait.Tests

def specimen (limit post answer : String) :=
  "const obj={iterable:{[Symbol.asyncIterator](){return {i:0,next(){if(this.i<" ++
  limit ++ "){return Promise.resolve({value:this.i" ++ post ++
  ",done:false});}return Promise.resolve({done:true});}};}}};" ++
  "async function checkAssertions(){let count=0;for await(const num of obj?.iterable)" ++
  "{count+=num;}assert.sameValue(" ++ answer ++ ",count);}asyncTest(checkAssertions);"

def readTest (src : String) : Option Program :=
  match Optional.lex src with
  | .ok ts => parse ts
  | .error _ => none

theorem reads : readTest (specimen "2" "++" "1") = some ⟨2,1⟩ := by kernel_rfl

theorem empty : check ⟨0,0⟩ = true := by kernel_rfl

theorem success : check ⟨2,1⟩ = true := by kernel_rfl

theorem wrong : check ⟨2,2⟩ = false := by kernel_rfl

theorem no_inline : (driver ⟨2,1⟩).run 3 = none := by kernel_rfl

theorem postfixBoundary : readTest (specimen "1" "/*\n*/++" "0") = none := by kernel_rfl

theorem before_decimal : Optional.piece true '?' ['.','0','x'] = none := by kernel_rfl

theorem trailing : readTest (specimen "0" "++" "0" ++ "x();") = none := by kernel_rfl

theorem outside : readTest (specimen "17" "++" "0") = none := by kernel_rfl

theorem skipped :
    Optional.get inert (space 2) .undef (fun _ => none) 0 = some (.normal .undef,space 2) :=
  (Optional.skipped inert (space 2) (fun _ => none) 0).1

end JsProof.Test262.OptionalAwait.Tests

#print axioms JsProof.Test262.Optional.Index
#print axioms JsProof.Test262.Optional.constant
#print axioms JsProof.Test262.Optional.get
#print axioms JsProof.Test262.Optional.field
#print axioms JsProof.Test262.Optional.nested
#print axioms JsProof.Test262.Optional.skipped
#print axioms JsProof.Test262.Optional.receiver
#print axioms JsProof.Test262.Optional.index_after
#print axioms JsProof.Test262.Optional.skipped_after
#print axioms JsProof.Test262.Optional.thrown_after
#print axioms JsProof.Test262.Optional.link
#print axioms JsProof.Test262.Optional.piece
#print axioms JsProof.Test262.Optional.scan
#print axioms JsProof.Test262.Optional.lex
#print axioms JsProof.Test262.Optional.no_digit
#print axioms JsProof.Test262.OptionalAwait.Program
#print axioms JsProof.Test262.OptionalAwait.partialSum
#print axioms JsProof.Test262.OptionalAwait.inert
#print axioms JsProof.Test262.OptionalAwait.method
#print axioms JsProof.Test262.OptionalAwait.space
#print axioms JsProof.Test262.OptionalAwait.enter
#print axioms JsProof.Test262.OptionalAwait.entered
#print axioms JsProof.Test262.OptionalAwait.read
#print axioms JsProof.Test262.OptionalAwait.advance
#print axioms JsProof.Test262.OptionalAwait.read_current
#print axioms JsProof.Test262.OptionalAwait.advanced
#print axioms JsProof.Test262.OptionalAwait.Reply
#print axioms JsProof.Test262.OptionalAwait.result
#print axioms JsProof.Test262.OptionalAwait.inspect
#print axioms JsProof.Test262.OptionalAwait.read_reply
#print axioms JsProof.Test262.OptionalAwait.done_reply
#print axioms JsProof.Test262.OptionalAwait.pull
#print axioms JsProof.Test262.OptionalAwait.pull_more
#print axioms JsProof.Test262.OptionalAwait.pull_end
#print axioms JsProof.Test262.OptionalAwait.Data
#print axioms JsProof.Test262.OptionalAwait.Tag
#print axioms JsProof.Test262.OptionalAwait.State
#print axioms JsProof.Test262.OptionalAwait.Snapshot
#print axioms JsProof.Test262.OptionalAwait.token
#print axioms JsProof.Test262.OptionalAwait.block
#print axioms JsProof.Test262.OptionalAwait.request
#print axioms JsProof.Test262.OptionalAwait.beginLoop
#print axioms JsProof.Test262.OptionalAwait.asserted
#print axioms JsProof.Test262.OptionalAwait.reported
#print axioms JsProof.Test262.OptionalAwait.resume
#print axioms JsProof.Test262.OptionalAwait.react
#print axioms JsProof.Test262.OptionalAwait.accept
#print axioms JsProof.Test262.OptionalAwait.driver
#print axioms JsProof.Test262.OptionalAwait.complete
#print axioms JsProof.Test262.OptionalAwait.final
#print axioms JsProof.Test262.OptionalAwait.atPull
#print axioms JsProof.Test262.OptionalAwait.pending
#print axioms JsProof.Test262.OptionalAwait.waiting
#print axioms JsProof.Test262.OptionalAwait.at_pull
#print axioms JsProof.Test262.OptionalAwait.requested
#print axioms JsProof.Test262.OptionalAwait.progressed
#print axioms JsProof.Test262.OptionalAwait.compared
#print axioms JsProof.Test262.OptionalAwait.Ready
#print axioms JsProof.Test262.OptionalAwait.init
#print axioms JsProof.Test262.OptionalAwait.launched
#print axioms JsProof.Test262.OptionalAwait.prepared
#print axioms JsProof.Test262.OptionalAwait.pushed
#print axioms JsProof.Test262.OptionalAwait.raised
#print axioms JsProof.Test262.OptionalAwait.pushed_lookup
#print axioms JsProof.Test262.OptionalAwait.popped
#print axioms JsProof.Test262.OptionalAwait.Ready.pushed
#print axioms JsProof.Test262.OptionalAwait.resumed
#print axioms JsProof.Test262.OptionalAwait.reportedJob
#print axioms JsProof.Test262.OptionalAwait.supported
#print axioms JsProof.Test262.OptionalAwait.comparedState
#print axioms JsProof.Test262.OptionalAwait.ended
#print axioms JsProof.Test262.OptionalAwait.continuing
#print axioms JsProof.Test262.OptionalAwait.total
#print axioms JsProof.Test262.OptionalAwait.accepted
#print axioms JsProof.Test262.OptionalAwait.check
#print axioms JsProof.Test262.OptionalAwait.check_iff
#print axioms JsProof.Test262.OptionalAwait.exact_answer
#print axioms JsProof.Test262.OptionalAwait.exact_budget
#print axioms JsProof.Test262.OptionalAwait.Safe
#print axioms JsProof.Test262.OptionalAwait.sum_bound
#print axioms JsProof.Test262.OptionalAwait.units
#print axioms JsProof.Test262.OptionalAwait.count_exact
#print axioms JsProof.Test262.OptionalAwait.comparison_exact
#print axioms JsProof.Test262.OptionalAwait.observations
#print axioms JsProof.Test262.OptionalAwait.failed
#print axioms JsProof.Test262.OptionalAwait.integer
#print axioms JsProof.Test262.OptionalAwait.iterable
#print axioms JsProof.Test262.OptionalAwait.callback
#print axioms JsProof.Test262.OptionalAwait.syntaxTree
#print axioms JsProof.Test262.OptionalAwait.parse
#print axioms JsProof.Test262.OptionalAwait.safe
#print axioms JsProof.Test262.OptionalAwait.Pass
#print axioms JsProof.Test262.OptionalAwait.pass_both
#print axioms JsProof.Test262.OptionalAwait.checked
#print axioms JsProof.Test262.OptionalAwait.replay
#print axioms JsProof.Test262.OptionalAwait.Tests.reads
#print axioms JsProof.Test262.OptionalAwait.Tests.empty
#print axioms JsProof.Test262.OptionalAwait.Tests.success
#print axioms JsProof.Test262.OptionalAwait.Tests.wrong
#print axioms JsProof.Test262.OptionalAwait.Tests.no_inline
#print axioms JsProof.Test262.OptionalAwait.Tests.postfixBoundary
#print axioms JsProof.Test262.OptionalAwait.Tests.before_decimal
#print axioms JsProof.Test262.OptionalAwait.Tests.trailing
#print axioms JsProof.Test262.OptionalAwait.Tests.outside
#print axioms JsProof.Test262.OptionalAwait.Tests.skipped
