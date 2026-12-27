import Test262ForOfClose
import Test262Reflexivity

set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForOf.Close.Tests

def accepts {α β : Type} (d : Profile α β) (src : String) : Bool :=
  match lexAll src with
  | .ok ts => match d.read ts with
    | some p => d.check p
    | none => false
  | .error _ => false


def access (seen : String) :=
  "var iterationCount=0;var returnGets=0;var iterable={};" ++
  "iterable[Symbol.iterator]=function(){return {" ++
  "next:function(){return {value:42,done:false};}," ++
  "get return(){returnGets+=1;return null;},};};" ++
  "for(var x of iterable){iterationCount+=1;break;}" ++
  "assert.sameValue(returnGets," ++ seen ++ ");"

theorem once : accepts profile (access "1") = true := by kernel_rfl

def closes (n : String) :=
  "var iterationCount=0;var startedCount=0;var finallyCount=0;" ++
  "function* values(){ startedCount+=1;try{yield;throw new Test262Error();}" ++
  "finally{finallyCount+=1;}throw new Test262Error();}" ++
  "var iterable=values();assert.sameValue(startedCount,0);" ++
  "L:do{for(var x of iterable){" ++
  "assert.sameValue(finallyCount,0);iterationCount+=1;continue L;}}" ++
  "while(false);assert.sameValue(finallyCount," ++ n ++ ");"

theorem outward : accepts profile (closes "1") = true := by kernel_rfl

theorem no_skipping : accepts profile (access "0") = false := by kernel_rfl

theorem finalizer_required : accepts profile (closes "0") = false := by kernel_rfl

theorem no_extra_return :
    accepts profile ((closes "1") ++ "iterable.return();") = false := by kernel_rfl

theorem invalid_suspension :
    accepts profile "var iterationCount=0;for(var x of iterable){iterationCount+=1;}" = false :=
  by kernel_rfl

theorem primitive_result :
    let c := CleanupFor (.object ⟨false,.answer .null,.method true .primitive⟩)
    let s := initialized (.throwing .custom)
    let final := c.close (.stop none none) s
    (final.1,final.2.trace,final.2.returns) =
      (.raised .typeError,[.getReturn,.callReturn],1) := by rfl

theorem body_error_wins :
    let c := CleanupFor (.object ⟨false,.answer .null,.method true .primitive⟩)
    let s := initialized (.throwing .custom)
    let final := c.close (.raised .ordinary) s
    (final.1,final.2.trace,final.2.returns) =
      (.raised .ordinary,[.getReturn,.callReturn],1) := by rfl

theorem value_error :
    let p : Plan := ⟨.object ⟨false,.valueError .custom,.method true .object⟩,[],
      .expect .test,[],blank,[⟨.loops,0,none⟩]⟩
    p.eval.map (fun r => (r.state.trace,r.state.returns,r.exit,p.valid r)) =
      some ([.next,.done,.value],0,.raised .custom,false) := by rfl

theorem failed_assertion_cannot_pass :
    let p : Plan := ⟨.object ⟨false,.answer .null,.method true .object⟩,[],
      .expect .test,[⟨.returns,1,none⟩],.stop none none,[⟨.loops,0,none⟩]⟩
    profile.check p = false := by rfl

theorem no_illegal_jump :
    instruction .top [⟨.word "continue",false⟩,⟨.word "L",false⟩,⟨.semi,false⟩]
      = none := by kernel_rfl

end JsProof.Test262.ForOf.Close.Tests

#print axioms JsProof.Test262.ForOf.Close.Count
#print axioms JsProof.Test262.ForOf.Close.Probe
#print axioms JsProof.Test262.ForOf.Close.Lookup
#print axioms JsProof.Test262.ForOf.Close.Next
#print axioms JsProof.Test262.ForOf.Close.ObjectCode
#print axioms JsProof.Test262.ForOf.Close.Producer
#print axioms JsProof.Test262.ForOf.Close.Expect
#print axioms JsProof.Test262.ForOf.Close.Surround
#print axioms JsProof.Test262.ForOf.Close.Plan
#print axioms JsProof.Test262.ForOf.Close.Event
#print axioms JsProof.Test262.ForOf.Close.Seen
#print axioms JsProof.Test262.ForOf.Close.State
#print axioms JsProof.Test262.ForOf.Close.State.emit
#print axioms JsProof.Test262.ForOf.Close.State.counter
#print axioms JsProof.Test262.ForOf.Close.inspect
#print axioms JsProof.Test262.ForOf.Close.approved
#print axioms JsProof.Test262.ForOf.Close.initialized
#print axioms JsProof.Test262.ForOf.Close.protocol
#print axioms JsProof.Test262.ForOf.Close.acquire
#print axioms JsProof.Test262.ForOf.Close.invoke
#print axioms JsProof.Test262.ForOf.Close.CleanupFor
#print axioms JsProof.Test262.ForOf.Close.pull
#print axioms JsProof.Test262.ForOf.Close.beforeBody
#print axioms JsProof.Test262.ForOf.Close.doBody
#print axioms JsProof.Test262.ForOf.Close.engine
#print axioms JsProof.Test262.ForOf.Close.Surround.accepts
#print axioms JsProof.Test262.ForOf.Close.Plan.start
#print axioms JsProof.Test262.ForOf.Close.Plan.eval
#print axioms JsProof.Test262.ForOf.Close.Plan.checks
#print axioms JsProof.Test262.ForOf.Close.Plan.valid
#print axioms JsProof.Test262.ForOf.Close.prepared
#print axioms JsProof.Test262.ForOf.Close.last
#print axioms JsProof.Test262.ForOf.Close.every_seen
#print axioms JsProof.Test262.ForOf.Close.accepts_all
#print axioms JsProof.Test262.ForOf.Close.interior_count
#print axioms JsProof.Test262.ForOf.Close.inspection_order
#print axioms JsProof.Test262.ForOf.Close.failure_before_body
#print axioms JsProof.Test262.ForOf.Close.closed_after_body
#print axioms JsProof.Test262.ForOf.Close.no_body_throw
#print axioms JsProof.Test262.ForOf.Close.throwing_generator
#print axioms JsProof.Test262.ForOf.Close.protected_start
#print axioms JsProof.Test262.ForOf.Close.trailing_skipped
#print axioms JsProof.Test262.ForOf.Close.close_protected
#print axioms JsProof.Test262.ForOf.Close.method_result
#print axioms JsProof.Test262.ForOf.Close.absent_after_get
#print axioms JsProof.Test262.ForOf.Close.suppressed_lookup
#print axioms JsProof.Test262.ForOf.Close.handler_difference
#print axioms JsProof.Test262.ForOf.Close.close_history
#print axioms JsProof.Test262.ForOf.Close.exact_body
#print axioms JsProof.Test262.ForOf.Close.counter
#print axioms JsProof.Test262.ForOf.Close.Fields
#print axioms JsProof.Test262.ForOf.Close.Fields.has
#print axioms JsProof.Test262.ForOf.Close.declarations
#print axioms JsProof.Test262.ForOf.Close.optionalUpdate
#print axioms JsProof.Test262.ForOf.Close.returning
#print axioms JsProof.Test262.ForOf.Close.resultValue
#print axioms JsProof.Test262.ForOf.Close.resultObject
#print axioms JsProof.Test262.ForOf.Close.method
#print axioms JsProof.Test262.ForOf.Close.readNext
#print axioms JsProof.Test262.ForOf.Close.readCall
#print axioms JsProof.Test262.ForOf.Close.readGetter
#print axioms JsProof.Test262.ForOf.Close.readReturn
#print axioms JsProof.Test262.ForOf.Close.objectCode
#print axioms JsProof.Test262.ForOf.Close.protectedGenerator
#print axioms JsProof.Test262.ForOf.Close.setup
#print axioms JsProof.Test262.ForOf.Close.readProbe
#print axioms JsProof.Test262.ForOf.Close.comparisons
#print axioms JsProof.Test262.ForOf.Close.opening
#print axioms JsProof.Test262.ForOf.Close.closing
#print axioms JsProof.Test262.ForOf.Close.instruction
#print axioms JsProof.Test262.ForOf.Close.read
#print axioms JsProof.Test262.ForOf.Close.profile
#print axioms JsProof.Test262.ForOf.Close.checked
#print axioms JsProof.Test262.ForOf.Close.body_failed
#print axioms JsProof.Test262.ForOf.Close.body_passed
#print axioms JsProof.Test262.ForOf.Close.Tests.once
#print axioms JsProof.Test262.ForOf.Close.Tests.outward
#print axioms JsProof.Test262.ForOf.Close.Tests.no_skipping
#print axioms JsProof.Test262.ForOf.Close.Tests.finalizer_required
#print axioms JsProof.Test262.ForOf.Close.Tests.no_extra_return
#print axioms JsProof.Test262.ForOf.Close.Tests.invalid_suspension
#print axioms JsProof.Test262.ForOf.Close.Tests.primitive_result
#print axioms JsProof.Test262.ForOf.Close.Tests.body_error_wins
#print axioms JsProof.Test262.ForOf.Close.Tests.value_error
#print axioms JsProof.Test262.ForOf.Close.Tests.failed_assertion_cannot_pass
#print axioms JsProof.Test262.ForOf.Close.Tests.no_illegal_jump
