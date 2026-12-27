import Test262AsyncGenEnter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncGenEnter.Tests


def accepts (profile : Profile) (input : String) : Bool :=
  match lexAll input with
  | .ok ts => match parse ts with
    | some p => check profile p
    | none => false
  | .error _ => false

def shell := "var fn=async function*(){};"

def imported (text : String) : String :=
  "var other=$262.createRealm().global;var fn=other.eval('" ++ text ++ "');"

def sequence (pre value label : String) : String :=
  pre ++ "var AsyncGeneratorPrototype=Object.getPrototypeOf(fn.prototype);" ++
  "fn.prototype=" ++ value ++ ";assert.sameValue(Object.getPrototypeOf(fn())," ++
  "AsyncGeneratorPrototype,'fn.prototype is " ++ label ++ "');"

theorem sibling : accepts .otherFallback
    (sequence (imported inner) "77" "a Number") = true := by kernel_rfl

theorem wrong_operand : accepts .localFallback
    (sequence shell "{}" "a Number") = false := by kernel_rfl

def delayed (sep : String) : String :=
  "var g=async function*(a=(g.prototype=null)){}" ++ sep ++
  "var oldPrototype=g.prototype;var it=g();" ++
  "assert.notSameValue(Object.getPrototypeOf(it),oldPrototype);"

theorem uses_asi : accepts .timing (delayed "/*\n*/") = true := by kernel_rfl

theorem rejects_missing_separator : accepts .timing (delayed "/**/") = false := by kernel_rfl

theorem different_callback : accepts .otherFallback
    (sequence (imported "(0, function* () {})") "1" "a Number") = false := by kernel_rfl

theorem foreign_not_local : accepts .localFallback
    (sequence (imported inner) "Symbol()" "a Symbol") = false := by kernel_rfl

theorem local_not_foreign : accepts .otherFallback
    (sequence shell "false" "a Boolean") = false := by kernel_rfl

theorem wrong_label : accepts .localFallback
    (sequence shell "'x'" "a Boolean") = false := by kernel_rfl

theorem extra_text : accepts .localFallback
    (sequence shell "undefined" "undefined" ++ "fn();") = false := by kernel_rfl

theorem line_break : accepts .localFallback
    (sequence "var fn=async/*\n*/function*(){};" "null" "null") = false := by kernel_rfl

theorem nonfallback_if_supplied (k : Family) (flag : Bool) :
    ∃ t o, invoke (Factory.mk k false "g") (Factory.mk k false "g").create
      (.initializer (.primitive .null) (.primitive (.flag flag))) = some (o,t) ∧
      o.parent = originals := by
  obtain ⟨t,o,h,_,parent,_⟩ :=
    when_supplied (Factory.mk k false "g") (.primitive .null) (.primitive (.flag flag))
      (by intro eq; cases eq)
  exact ⟨t,o,h,parent⟩

theorem ordered : check .localFallback
    (.fallback false .symbol [.flag true,.symbol,.symbol,.null]) = true := by kernel_rfl


end JsProof.Test262.AsyncGenEnter.Tests

#print axioms JsProof.Test262.AsyncGenEnter.Family
#print axioms JsProof.Test262.AsyncGenEnter.Factory
#print axioms JsProof.Test262.AsyncGenEnter.Factory.origin
#print axioms JsProof.Test262.AsyncGenEnter.Factory.source
#print axioms JsProof.Test262.AsyncGenEnter.intrinsic
#print axioms JsProof.Test262.AsyncGenEnter.Factory.defaultProto
#print axioms JsProof.Test262.AsyncGenEnter.fromConstructor
#print axioms JsProof.Test262.AsyncGenEnter.from_object
#print axioms JsProof.Test262.AsyncGenEnter.callee_realm
#print axioms JsProof.Test262.AsyncGenEnter.disjoint
#print axioms JsProof.Test262.AsyncGenEnter.originals
#print axioms JsProof.Test262.AsyncGenEnter.functionId
#print axioms JsProof.Test262.AsyncGenEnter.protoKey
#print axioms JsProof.Test262.AsyncGenEnter.Factory.ownObject
#print axioms JsProof.Test262.AsyncGenEnter.Factory.callable
#print axioms JsProof.Test262.AsyncGenEnter.Factory.create
#print axioms JsProof.Test262.AsyncGenEnter.Writable
#print axioms JsProof.Test262.AsyncGenEnter.saved
#print axioms JsProof.Test262.AsyncGenEnter.observed
#print axioms JsProof.Test262.AsyncGenEnter.parentOfSaved
#print axioms JsProof.Test262.AsyncGenEnter.setPrototype
#print axioms JsProof.Test262.AsyncGenEnter.fresh
#print axioms JsProof.Test262.AsyncGenEnter.Writable.read
#print axioms JsProof.Test262.AsyncGenEnter.Writable.replace
#print axioms JsProof.Test262.AsyncGenEnter.Source
#print axioms JsProof.Test262.AsyncGenEnter.Event
#print axioms JsProof.Test262.AsyncGenEnter.Source.value
#print axioms JsProof.Test262.AsyncGenEnter.Source.bound
#print axioms JsProof.Test262.AsyncGenEnter.Source.events
#print axioms JsProof.Test262.AsyncGenEnter.Entry
#print axioms JsProof.Test262.AsyncGenEnter.enter
#print axioms JsProof.Test262.AsyncGenEnter.Preserved
#print axioms JsProof.Test262.AsyncGenEnter.prepared
#print axioms JsProof.Test262.AsyncGenEnter.Suspension
#print axioms JsProof.Test262.AsyncGenEnter.initial
#print axioms JsProof.Test262.AsyncGenEnter.instanceObject
#print axioms JsProof.Test262.AsyncGenEnter.Observation
#print axioms JsProof.Test262.AsyncGenEnter.invoke
#print axioms JsProof.Test262.AsyncGenEnter.expected
#print axioms JsProof.Test262.AsyncGenEnter.Advanced
#print axioms JsProof.Test262.AsyncGenEnter.invoke_exact
#print axioms JsProof.Test262.AsyncGenEnter.Source.Reset
#print axioms JsProof.Test262.AsyncGenEnter.applyAll
#print axioms JsProof.Test262.AsyncGenEnter.Trace
#print axioms JsProof.Test262.AsyncGenEnter.total
#print axioms JsProof.Test262.AsyncGenEnter.Trace.replay
#print axioms JsProof.Test262.AsyncGenEnter.trace_iff
#print axioms JsProof.Test262.AsyncGenEnter.Trace.length
#print axioms JsProof.Test262.AsyncGenEnter.Trace.frame
#print axioms JsProof.Test262.AsyncGenEnter.Trace.newer
#print axioms JsProof.Test262.AsyncGenEnter.id_mem
#print axioms JsProof.Test262.AsyncGenEnter.Trace.unique
#print axioms JsProof.Test262.AsyncGenEnter.Trace.retained
#print axioms JsProof.Test262.AsyncGenEnter.Trace.fallback
#print axioms JsProof.Test262.AsyncGenEnter.Payload
#print axioms JsProof.Test262.AsyncGenEnter.Payload.eval
#print axioms JsProof.Test262.AsyncGenEnter.Payload.label
#print axioms JsProof.Test262.AsyncGenEnter.requests
#print axioms JsProof.Test262.AsyncGenEnter.requests_count
#print axioms JsProof.Test262.AsyncGenEnter.requests_reset
#print axioms JsProof.Test262.AsyncGenEnter.Profile
#print axioms JsProof.Test262.AsyncGenEnter.Program
#print axioms JsProof.Test262.AsyncGenEnter.Program.profile
#print axioms JsProof.Test262.AsyncGenEnter.Program.fn
#print axioms JsProof.Test262.AsyncGenEnter.timingSource
#print axioms JsProof.Test262.AsyncGenEnter.Program.calls
#print axioms JsProof.Test262.AsyncGenEnter.Program.count
#print axioms JsProof.Test262.AsyncGenEnter.Program.nonempty
#print axioms JsProof.Test262.AsyncGenEnter.Program.calls_count
#print axioms JsProof.Test262.AsyncGenEnter.Program.reset
#print axioms JsProof.Test262.AsyncGenEnter.Program.capture
#print axioms JsProof.Test262.AsyncGenEnter.Program.shouldMatch
#print axioms JsProof.Test262.AsyncGenEnter.Program.agrees
#print axioms JsProof.Test262.AsyncGenEnter.Program.reference
#print axioms JsProof.Test262.AsyncGenEnter.Program.captured
#print axioms JsProof.Test262.AsyncGenEnter.Program.matches_reference
#print axioms JsProof.Test262.AsyncGenEnter.History
#print axioms JsProof.Test262.AsyncGenEnter.Program.evaluate
#print axioms JsProof.Test262.AsyncGenEnter.all_agree
#print axioms JsProof.Test262.AsyncGenEnter.evaluate_iff
#print axioms JsProof.Test262.AsyncGenEnter.Tokens
#print axioms JsProof.Test262.AsyncGenEnter.lexAll
#print axioms JsProof.Test262.AsyncGenEnter.begin
#print axioms JsProof.Test262.AsyncGenEnter.timing
#print axioms JsProof.Test262.AsyncGenEnter.anonymous
#print axioms JsProof.Test262.AsyncGenEnter.inner
#print axioms JsProof.Test262.AsyncGenEnter.indirect
#print axioms JsProof.Test262.AsyncGenEnter.indirectValid
#print axioms JsProof.Test262.AsyncGenEnter.create
#print axioms JsProof.Test262.AsyncGenEnter.payload
#print axioms JsProof.Test262.AsyncGenEnter.probe
#print axioms JsProof.Test262.AsyncGenEnter.rest
#print axioms JsProof.Test262.AsyncGenEnter.fallback
#print axioms JsProof.Test262.AsyncGenEnter.parse
#print axioms JsProof.Test262.AsyncGenEnter.check
#print axioms JsProof.Test262.AsyncGenEnter.check_iff
#print axioms JsProof.Test262.AsyncGenEnter.before_create
#print axioms JsProof.Test262.AsyncGenEnter.when_supplied
#print axioms JsProof.Test262.AsyncGenEnter.other_realm
#print axioms JsProof.Test262.AsyncGenEnter.Pass
#print axioms JsProof.Test262.AsyncGenEnter.pass
#print axioms JsProof.Test262.AsyncGenEnter.Pass.replay
#print axioms JsProof.Test262.AsyncGenEnter.Pass.observed
#print axioms JsProof.Test262.AsyncGenEnter.Tests.sibling
#print axioms JsProof.Test262.AsyncGenEnter.Tests.wrong_operand
#print axioms JsProof.Test262.AsyncGenEnter.Tests.uses_asi
#print axioms JsProof.Test262.AsyncGenEnter.Tests.rejects_missing_separator
#print axioms JsProof.Test262.AsyncGenEnter.Tests.different_callback
#print axioms JsProof.Test262.AsyncGenEnter.Tests.foreign_not_local
#print axioms JsProof.Test262.AsyncGenEnter.Tests.local_not_foreign
#print axioms JsProof.Test262.AsyncGenEnter.Tests.wrong_label
#print axioms JsProof.Test262.AsyncGenEnter.Tests.extra_text
#print axioms JsProof.Test262.AsyncGenEnter.Tests.line_break
#print axioms JsProof.Test262.AsyncGenEnter.Tests.nonfallback_if_supplied
#print axioms JsProof.Test262.AsyncGenEnter.Tests.ordered
