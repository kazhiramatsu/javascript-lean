import Test262LiteralCopy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.LiteralCopy.Tests

def sample : Program :=
  ⟨.spreadEnumerable,GeneratorMeta.ascii "initial",GeneratorMeta.ascii "descriptor",GeneratorMeta.ascii "read"⟩

theorem reads_from_get : check true sample = true := by kernel_rfl
theorem needs_property : check false sample = false := by kernel_rfl
theorem excluded_hidden : check false {form := .restExcluded} = true := by kernel_rfl

theorem order_rest : check false {form := .restOrder} = true := by kernel_rfl
theorem spread_access : check false {form := .spreadExisting} = true := by kernel_rfl
theorem ordinary_gate : check true {form := .spreadOrder} = false := by kernel_rfl
theorem different : report sample one =
    some (.data (text (GeneratorMeta.ascii "descriptor")) false false true) := by kernel_rfl

def read (src : String) := match lex src with
  | .ok ts => (parse ts).isSome
  | .error _ => false

def fixture (x : String) :=
  "var getOwnKeys=[];var ownKeysResult=[Symbol(),'foo','0'];" ++
  "var proxy=new Proxy({},{getOwnPropertyDescriptor:function(_target,key){getOwnKeys.push(key);}," ++
  "ownKeys:function(){return /* order */ ownKeysResult;},});" ++
  "let {...$}=proxy;assert.compareArray(getOwnKeys," ++ x ++ ");"

theorem rest_complete : read (fixture "ownKeysResult") = true := by kernel_rfl
theorem missing_source : read (fixture "getOwnKeys") = false := by kernel_rfl
theorem append_effect : read (fixture "ownKeysResult" ++ "f();") = false := by kernel_rfl


end JsProof.Test262.LiteralCopy.Tests

#print axioms JsProof.Test262.LiteralCopy.Ordered
#print axioms JsProof.Test262.LiteralCopy.normal_step
#print axioms JsProof.Test262.LiteralCopy.traversal
#print axioms JsProof.Test262.LiteralCopy.sequence
#print axioms JsProof.Test262.LiteralCopy.descriptors
#print axioms JsProof.Test262.LiteralCopy.reads
#print axioms JsProof.Test262.LiteralCopy.shown
#print axioms JsProof.Test262.LiteralCopy.writes
#print axioms JsProof.Test262.LiteralCopy.Ordered.exact
#print axioms JsProof.Test262.LiteralCopy.filtered
#print axioms JsProof.Test262.LiteralCopy.Form
#print axioms JsProof.Test262.LiteralCopy.Program
#print axioms JsProof.Test262.LiteralCopy.property
#print axioms JsProof.Test262.LiteralCopy.one
#print axioms JsProof.Test262.LiteralCopy.two
#print axioms JsProof.Test262.LiteralCopy.order
#print axioms JsProof.Test262.LiteralCopy.hide
#print axioms JsProof.Test262.LiteralCopy.expose
#print axioms JsProof.Test262.LiteralCopy.outside
#print axioms JsProof.Test262.LiteralCopy.inside
#print axioms JsProof.Test262.LiteralCopy.listed
#print axioms JsProof.Test262.LiteralCopy.exclude
#print axioms JsProof.Test262.LiteralCopy.wanted
#print axioms JsProof.Test262.LiteralCopy.picks
#print axioms JsProof.Test262.LiteralCopy.text
#print axioms JsProof.Test262.LiteralCopy.report
#print axioms JsProof.Test262.LiteralCopy.report_values
#print axioms JsProof.Test262.LiteralCopy.access_filter
#print axioms JsProof.Test262.LiteralCopy.descriptor_filter
#print axioms JsProof.Test262.LiteralCopy.Memory
#print axioms JsProof.Test262.LiteralCopy.Store
#print axioms JsProof.Test262.LiteralCopy.target
#print axioms JsProof.Test262.LiteralCopy.handler
#print axioms JsProof.Test262.LiteralCopy.proxy
#print axioms JsProof.Test262.LiteralCopy.ownTrap
#print axioms JsProof.Test262.LiteralCopy.keysTrap
#print axioms JsProof.Test262.LiteralCopy.getTrap
#print axioms JsProof.Test262.LiteralCopy.dest
#print axioms JsProof.Test262.LiteralCopy.plain
#print axioms JsProof.Test262.LiteralCopy.base
#print axioms JsProof.Test262.LiteralCopy.calls
#print axioms JsProof.Test262.LiteralCopy.methodName
#print axioms JsProof.Test262.LiteralCopy.lookupTrap
#print axioms JsProof.Test262.LiteralCopy.snapshot
#print axioms JsProof.Test262.LiteralCopy.recordOwn
#print axioms JsProof.Test262.LiteralCopy.recordGet
#print axioms JsProof.Test262.LiteralCopy.hooks
#print axioms JsProof.Test262.LiteralCopy.ops
#print axioms JsProof.Test262.LiteralCopy.allowed
#print axioms JsProof.Test262.LiteralCopy.distinct
#print axioms JsProof.Test262.LiteralCopy.repeated_rejected
#print axioms JsProof.Test262.LiteralCopy.enumerable
#print axioms JsProof.Test262.LiteralCopy.update
#print axioms JsProof.Test262.LiteralCopy.verify
#print axioms JsProof.Test262.LiteralCopy.Checked
#print axioms JsProof.Test262.LiteralCopy.verified
#print axioms JsProof.Test262.LiteralCopy.verifyAll
#print axioms JsProof.Test262.LiteralCopy.Checks
#print axioms JsProof.Test262.LiteralCopy.checked_all
#print axioms JsProof.Test262.LiteralCopy.initialDest
#print axioms JsProof.Test262.LiteralCopy.readExcluded
#print axioms JsProof.Test262.LiteralCopy.Excluded
#print axioms JsProof.Test262.LiteralCopy.prefix_reads
#print axioms JsProof.Test262.LiteralCopy.no_traps
#print axioms JsProof.Test262.LiteralCopy.start
#print axioms JsProof.Test262.LiteralCopy.entry
#print axioms JsProof.Test262.LiteralCopy.Result
#print axioms JsProof.Test262.LiteralCopy.consistent
#print axioms JsProof.Test262.LiteralCopy.run
#print axioms JsProof.Test262.LiteralCopy.Execution
#print axioms JsProof.Test262.LiteralCopy.run_iff
#print axioms JsProof.Test262.LiteralCopy.observed
#print axioms JsProof.Test262.LiteralCopy.token
#print axioms JsProof.Test262.LiteralCopy.scan
#print axioms JsProof.Test262.LiteralCopy.lex
#print axioms JsProof.Test262.LiteralCopy.Read.binding
#print axioms JsProof.Test262.LiteralCopy.Read.empty
#print axioms JsProof.Test262.LiteralCopy.Read.label
#print axioms JsProof.Test262.LiteralCopy.Read.symbol
#print axioms JsProof.Test262.LiteralCopy.Read.list
#print axioms JsProof.Test262.LiteralCopy.Read.join
#print axioms JsProof.Test262.LiteralCopy.Read.push
#print axioms JsProof.Test262.LiteralCopy.Read.trap
#print axioms JsProof.Test262.LiteralCopy.Read.fullReport
#print axioms JsProof.Test262.LiteralCopy.Read.install
#print axioms JsProof.Test262.LiteralCopy.Read.compare
#print axioms JsProof.Test262.LiteralCopy.Read.compareFirst
#print axioms JsProof.Test262.LiteralCopy.Read.verify
#print axioms JsProof.Test262.LiteralCopy.Read.early
#print axioms JsProof.Test262.LiteralCopy.Read.enumerable
#print axioms JsProof.Test262.LiteralCopy.Read.excluded
#print axioms JsProof.Test262.LiteralCopy.Read.existing
#print axioms JsProof.Test262.LiteralCopy.Read.ordering
#print axioms JsProof.Test262.LiteralCopy.parse
#print axioms JsProof.Test262.LiteralCopy.probes
#print axioms JsProof.Test262.LiteralCopy.completion
#print axioms JsProof.Test262.LiteralCopy.check
#print axioms JsProof.Test262.LiteralCopy.Effects
#print axioms JsProof.Test262.LiteralCopy.check_iff
#print axioms JsProof.Test262.LiteralCopy.Pass
#print axioms JsProof.Test262.LiteralCopy.pass_both
#print axioms JsProof.Test262.LiteralCopy.replay
#print axioms JsProof.Test262.LiteralCopy.successful
#print axioms JsProof.Test262.LiteralCopy.no_reads
#print axioms JsProof.Test262.LiteralCopy.fresh_only
#print axioms JsProof.Test262.LiteralCopy.Tests.reads_from_get
#print axioms JsProof.Test262.LiteralCopy.Tests.needs_property
#print axioms JsProof.Test262.LiteralCopy.Tests.excluded_hidden
#print axioms JsProof.Test262.LiteralCopy.Tests.order_rest
#print axioms JsProof.Test262.LiteralCopy.Tests.spread_access
#print axioms JsProof.Test262.LiteralCopy.Tests.ordinary_gate
#print axioms JsProof.Test262.LiteralCopy.Tests.different
#print axioms JsProof.Test262.LiteralCopy.Tests.rest_complete
#print axioms JsProof.Test262.LiteralCopy.Tests.missing_source
#print axioms JsProof.Test262.LiteralCopy.Tests.append_effect
