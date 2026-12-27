import Test262ForOfUsing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForOf.Using.Tests

def proven (g : Goal) (src : String) : Bool :=
  match AsyncFromSync.lexAll src with
  | .ok ts => match parse g ts with
    | some p => check g p
    | none => false
  | .error _ => false

def awaited (gap : String) :=
  "asyncTest(async function(){await assert.throwsAsync(ReferenceError,async function(){" ++
  "let x={async [Symbol.asyncDispose](){}};for(await" ++ gap ++ "using x of [x]){}});});"

example : proven .asyncScript (awaited " /**/ ") = true := by kernel_rfl
example : proven .asyncScript (awaited "/*\n*/") = false := by kernel_rfl

example : proven .ordinary (awaited " ") = false := by kernel_rfl
example : proven .asyncModule (awaited " ") = false := by kernel_rfl

def syncHead (resource : String) :=
  "assert.throws(ReferenceError,function(){let x={" ++ resource ++
    "};for(using x of [x]){}});"

example : proven .ordinary (syncHead "[Symbol.dispose](){}") = true := by kernel_rfl
example : proven .ordinary (syncHead "[Symbol.asyncDispose](){}") = false := by kernel_rfl
example : proven .ordinary (syncHead "[Symbol.dispose](){throw 1;}") = false := by kernel_rfl

def list (decl bindingWord ret want : String) :=
  "let f=[undefined,undefined,undefined];const obj1={" ++ decl ++
  "};const obj2={" ++ decl ++ "};const obj3={" ++ decl ++
  "};let i=0;for(" ++ bindingWord ++ " x of [obj2,obj2,obj1]){" ++
  "f[i++]=function(){return" ++ ret ++ "x;};}" ++
  "assert.sameValue(f[0]()," ++ want ++ ",\"`f[0]()` returns `obj1`\");" ++
  "assert.sameValue(f[1](),obj2,\"`f[1]()` returns `obj2`\");" ++
  "assert.sameValue(f[2](),obj1,\"`f[2]()` returns `obj3`\");"

def sync (ret want : String) := list "[Symbol.dispose](){}" "using" ret want
def moduleCase (ret want : String) := list "async [Symbol.asyncDispose](){}" "await using" ret want

-- Diagnostic messages are fixed strings. Comparison operands and the
-- actual head references can change, including repeated references.
example : proven .ordinary (sync " " "obj2") = true := by kernel_rfl
example : proven .ordinary (sync " " "obj1") = false := by kernel_rfl
example : proven .ordinary (sync "\n" "obj2") = false := by kernel_rfl
example : proven .asyncModule (moduleCase " " "obj2") = true := by kernel_rfl
example : proven .asyncModule (moduleCase " " "obj1") = false := by kernel_rfl
example : proven .ordinary (moduleCase " " "obj2") = false := by kernel_rfl
example : proven .asyncModule (sync " " "obj2") = false := by kernel_rfl
example : proven .asyncModule (moduleCase " " "obj2" ++ "x();") = false := by kernel_rfl

example : add .sync 0 (node .async 0) [] = none := by kernel_rfl
example : call .sync 1 (record .sync 2) [] = none := by kernel_rfl
example : call .async 0 (record .async 0) [.undef] = none := by kernel_rfl
example : engine.run (scheduled 1) 0 = none := by kernel_rfl
example : host.run begin 5 = none := by kernel_rfl
example : (result success).map Host.reports = some [[.testError 0]] := by kernel_rfl


end JsProof.Test262.ForOf.Using.Tests

#print axioms JsProof.Test262.ForOf.Using.Hint
#print axioms JsProof.Test262.ForOf.Using.Hint.key
#print axioms JsProof.Test262.ForOf.Using.separate
#print axioms JsProof.Test262.ForOf.Using.owner
#print axioms JsProof.Test262.ForOf.Using.method
#print axioms JsProof.Test262.ForOf.Using.value
#print axioms JsProof.Test262.ForOf.Using.distinct_value
#print axioms JsProof.Test262.ForOf.Using.node
#print axioms JsProof.Test262.ForOf.Using.ordinary
#print axioms JsProof.Test262.ForOf.Using.Record
#print axioms JsProof.Test262.ForOf.Using.record
#print axioms JsProof.Test262.ForOf.Using.add
#print axioms JsProof.Test262.ForOf.Using.added
#print axioms JsProof.Test262.ForOf.Using.Result
#print axioms JsProof.Test262.ForOf.Using.returned
#print axioms JsProof.Test262.ForOf.Using.call
#print axioms JsProof.Test262.ForOf.Using.call_iff
#print axioms JsProof.Test262.ForOf.Using.success
#print axioms JsProof.Test262.ForOf.Using.AwaitState
#print axioms JsProof.Test262.ForOf.Using.schedule
#print axioms JsProof.Test262.ForOf.Using.scheduled
#print axioms JsProof.Test262.ForOf.Using.engine
#print axioms JsProof.Test262.ForOf.Using.resumed
#print axioms JsProof.Test262.ForOf.Using.resumed_once
#print axioms JsProof.Test262.ForOf.Using.exact_budget
#print axioms JsProof.Test262.ForOf.Using.Resume
#print axioms JsProof.Test262.ForOf.Using.reactions
#print axioms JsProof.Test262.ForOf.Using.resume_iff
#print axioms JsProof.Test262.ForOf.Using.Dispose
#print axioms JsProof.Test262.ForOf.Using.cleanup_iff
#print axioms JsProof.Test262.ForOf.Using.Visit
#print axioms JsProof.Test262.ForOf.Using.functionOf
#print axioms JsProof.Test262.ForOf.Using.visit
#print axioms JsProof.Test262.ForOf.Using.Enter
#print axioms JsProof.Test262.ForOf.Using.enter_iff
#print axioms JsProof.Test262.ForOf.Using.History
#print axioms JsProof.Test262.ForOf.Using.events
#print axioms JsProof.Test262.ForOf.Using.next_length
#print axioms JsProof.Test262.ForOf.Using.exact_history
#print axioms JsProof.Test262.ForOf.Using.history_iff
#print axioms JsProof.Test262.ForOf.Using.flat
#print axioms JsProof.Test262.ForOf.Using.returns
#print axioms JsProof.Test262.ForOf.Using.delivered
#print axioms JsProof.Test262.ForOf.Using.events_order
#print axioms JsProof.Test262.ForOf.Using.awaits
#print axioms JsProof.Test262.ForOf.Using.History.effects
#print axioms JsProof.Test262.ForOf.Using.History.result
#print axioms JsProof.Test262.ForOf.Using.History.distinct
#print axioms JsProof.Test262.ForOf.Using.initial
#print axioms JsProof.Test262.ForOf.Using.head
#print axioms JsProof.Test262.ForOf.Using.head_failure
#print axioms JsProof.Test262.ForOf.Using.Reaction
#print axioms JsProof.Test262.ForOf.Using.Job
#print axioms JsProof.Test262.ForOf.Using.Tasks
#print axioms JsProof.Test262.ForOf.Using.Host
#print axioms JsProof.Test262.ForOf.Using.reference
#print axioms JsProof.Test262.ForOf.Using.mismatch
#print axioms JsProof.Test262.ForOf.Using.callback
#print axioms JsProof.Test262.ForOf.Using.mainId
#print axioms JsProof.Test262.ForOf.Using.outerId
#print axioms JsProof.Test262.ForOf.Using.subjectId
#print axioms JsProof.Test262.ForOf.Using.carrierId
#print axioms JsProof.Test262.ForOf.Using.firstChild
#print axioms JsProof.Test262.ForOf.Using.checkedId
#print axioms JsProof.Test262.ForOf.Using.finalChild
#print axioms JsProof.Test262.ForOf.Using.adoptionChild
#print axioms JsProof.Test262.ForOf.Using.start
#print axioms JsProof.Test262.ForOf.Using.install
#print axioms JsProof.Test262.ForOf.Using.launch
#print axioms JsProof.Test262.ForOf.Using.matchesReference
#print axioms JsProof.Test262.ForOf.Using.output
#print axioms JsProof.Test262.ForOf.Using.reaction
#print axioms JsProof.Test262.ForOf.Using.deliver
#print axioms JsProof.Test262.ForOf.Using.host
#print axioms JsProof.Test262.ForOf.Using.expected
#print axioms JsProof.Test262.ForOf.Using.result
#print axioms JsProof.Test262.ForOf.Using.begin
#print axioms JsProof.Test262.ForOf.Using.advance
#print axioms JsProof.Test262.ForOf.Using.boundary
#print axioms JsProof.Test262.ForOf.Using.endState
#print axioms JsProof.Test262.ForOf.Using.subject_first
#print axioms JsProof.Test262.ForOf.Using.history
#print axioms JsProof.Test262.ForOf.Using.all_handled
#print axioms JsProof.Test262.ForOf.Using.needs_six
#print axioms JsProof.Test262.ForOf.Using.wrong_results
#print axioms JsProof.Test262.ForOf.Using.Done
#print axioms JsProof.Test262.ForOf.Using.once
#print axioms JsProof.Test262.ForOf.Using.unique
#print axioms JsProof.Test262.ForOf.Using.store
#print axioms JsProof.Test262.ForOf.Using.collectAt
#print axioms JsProof.Test262.ForOf.Using.keeps
#print axioms JsProof.Test262.ForOf.Using.saved
#print axioms JsProof.Test262.ForOf.Using.History.count
#print axioms JsProof.Test262.ForOf.Using.History.saved_calls
#print axioms JsProof.Test262.ForOf.Using.History.counter
#print axioms JsProof.Test262.ForOf.Using.Goal
#print axioms JsProof.Test262.ForOf.Using.Goal.kind
#print axioms JsProof.Test262.ForOf.Using.Program
#print axioms JsProof.Test262.ForOf.Using.blocked
#print axioms JsProof.Test262.ForOf.Using.Observed
#print axioms JsProof.Test262.ForOf.Using.Verified
#print axioms JsProof.Test262.ForOf.Using.check
#print axioms JsProof.Test262.ForOf.Using.reflect_values
#print axioms JsProof.Test262.ForOf.Using.observed_iff
#print axioms JsProof.Test262.ForOf.Using.check_iff
#print axioms JsProof.Test262.ForOf.Using.asyncPrefix
#print axioms JsProof.Test262.ForOf.Using.resource
#print axioms JsProof.Test262.ForOf.Using.beginLoop
#print axioms JsProof.Test262.ForOf.Using.callbackBody
#print axioms JsProof.Test262.ForOf.Using.shadow
#print axioms JsProof.Test262.ForOf.Using.sourceItem
#print axioms JsProof.Test262.ForOf.Using.declaration
#print axioms JsProof.Test262.ForOf.Using.assertion
#print axioms JsProof.Test262.ForOf.Using.captures
#print axioms JsProof.Test262.ForOf.Using.parse
#print axioms JsProof.Test262.ForOf.Using.Pass
#print axioms JsProof.Test262.ForOf.Using.ModulePass
#print axioms JsProof.Test262.ForOf.Using.pass_both
#print axioms JsProof.Test262.ForOf.Using.pass_module
#print axioms JsProof.Test262.ForOf.Using.replay
#print axioms JsProof.Test262.ForOf.Using.covered
#print axioms JsProof.Test262.ForOf.Using.after_await
