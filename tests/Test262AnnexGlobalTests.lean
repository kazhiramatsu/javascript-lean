import Test262AnnexGlobal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AnnexGlobal.Tests

def test (s : String) (completion : Bool := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => checkKind completion p

def setup := "var global=fnGlobalObject();"
def full := "enumerable:true,writable:true,configurable:false"
def hidden := "enumerable:false,writable:true,configurable:true"
def initial := "assert.sameValue(f,undefined);"
def probe (flags : String) (undo : Bool) :=
  "verifyProperty(global,'f',{" ++ flags ++ "}" ++ (if undo then ",{restore:true}" else "") ++ ");"
def define (flags : String) :=
  "Object.defineProperty(global,'f',{value:'x'," ++ flags ++ "});"
def first := "assert.sameValue(f,'x');"
def branch := "if(true)function f(){return 4;}else function _f(){}"
def call := "assert.sameValue(f(),4);"
def script (s : String) := "$262.evalScript(\u0060" ++ s ++ "\u0060);"
def host (shape a b c : String) := setup ++ define shape ++ script a ++ script b ++ script c
def fixed := host full (first ++ probe full true) branch (probe full false)
def hiddenBody := host hidden (first ++ probe hidden true) branch (call ++ probe hidden false)
def direct := setup ++ initial ++ probe full false ++ "{function f(){}}"

theorem fixedTransfer : test fixed = true := by kernel_rfl
theorem hiddenTransfer : test hiddenBody = true := by kernel_rfl
theorem initialData : test direct true = true := by kernel_rfl

theorem hostGate : test fixed true = false := by kernel_rfl
theorem directGate : test direct = false := by kernel_rfl
theorem trailing : test (fixed ++ "f();") = false := by kernel_rfl
theorem restore : test (host hidden (first ++ probe hidden false) branch (call ++ probe hidden false)) = false := by kernel_rfl
theorem middleExtra : test (host full (first ++ probe full true) (branch ++ "f();") (probe full false)) = false := by kernel_rfl
theorem missingCall : test (host hidden (first ++ probe hidden true) branch (probe hidden false)) = false := by kernel_rfl
theorem badFlags : test (setup ++ initial ++ probe hidden false ++ branch) true = false := by kernel_rfl
theorem wrongValue : test (setup ++ first ++ probe full false ++ branch) true = false := by kernel_rfl
theorem injected : test (host full (first ++ probe full true) "\u0024{f()}" (probe full false)) = false := by kernel_rfl
theorem mismatched : test (host hidden (first ++ probe hidden true) branch
    ("assert.sameValue(f(),7);" ++ probe hidden false)) = false := by kernel_rfl


end JsProof.Test262.AnnexGlobal.Tests

#print axioms JsProof.Test262.AnnexGlobal.alias
#print axioms JsProof.Test262.AnnexGlobal.flags
#print axioms JsProof.Test262.AnnexGlobal.clean
#print axioms JsProof.Test262.AnnexGlobal.checked
#print axioms JsProof.Test262.AnnexGlobal.verify
#print axioms JsProof.Test262.AnnexGlobal.Verified
#print axioms JsProof.Test262.AnnexGlobal.verify_iff
#print axioms JsProof.Test262.AnnexGlobal.Verified.restore
#print axioms JsProof.Test262.AnnexGlobal.Verified.fixed
#print axioms JsProof.Test262.AnnexGlobal.Verified.removed
#print axioms JsProof.Test262.AnnexGlobal.Verified.other
#print axioms JsProof.Test262.AnnexGlobal.Program
#print axioms JsProof.Test262.AnnexGlobal.bindGlobal
#print axioms JsProof.Test262.AnnexGlobal.aliases
#print axioms JsProof.Test262.AnnexGlobal.setup
#print axioms JsProof.Test262.AnnexGlobal.activate
#print axioms JsProof.Test262.AnnexGlobal.alternate
#print axioms JsProof.Test262.AnnexGlobal.Aliased
#print axioms JsProof.Test262.AnnexGlobal.aliased_iff
#print axioms JsProof.Test262.AnnexGlobal.Created
#print axioms JsProof.Test262.AnnexGlobal.Ordered
#print axioms JsProof.Test262.AnnexGlobal.Prepared
#print axioms JsProof.Test262.AnnexGlobal.ordered
#print axioms JsProof.Test262.AnnexGlobal.prepare
#print axioms JsProof.Test262.AnnexGlobal.prepared
#print axioms JsProof.Test262.AnnexGlobal.store
#print axioms JsProof.Test262.AnnexGlobal.Published
#print axioms JsProof.Test262.AnnexGlobal.store_iff
#print axioms JsProof.Test262.AnnexGlobal.Published.attributes
#print axioms JsProof.Test262.AnnexGlobal.fn
#print axioms JsProof.Test262.AnnexGlobal.Published.callable
#print axioms JsProof.Test262.AnnexGlobal.finish
#print axioms JsProof.Test262.AnnexGlobal.Finished
#print axioms JsProof.Test262.AnnexGlobal.finish_iff
#print axioms JsProof.Test262.AnnexGlobal.run
#print axioms JsProof.Test262.AnnexGlobal.Steps
#print axioms JsProof.Test262.AnnexGlobal.Runs
#print axioms JsProof.Test262.AnnexGlobal.run_iff
#print axioms JsProof.Test262.AnnexGlobal.Runs.unique
#print axioms JsProof.Test262.AnnexGlobal.Steps.restored
#print axioms JsProof.Test262.AnnexGlobal.Steps.prepared
#print axioms JsProof.Test262.AnnexGlobal.Steps.expected
#print axioms JsProof.Test262.AnnexGlobal.finalSlot
#print axioms JsProof.Test262.AnnexGlobal.called
#print axioms JsProof.Test262.AnnexGlobal.Effects
#print axioms JsProof.Test262.AnnexGlobal.Steps.effects
#print axioms JsProof.Test262.AnnexGlobal.truth
#print axioms JsProof.Test262.AnnexGlobal.reported
#print axioms JsProof.Test262.AnnexGlobal.insensitive
#print axioms JsProof.Test262.AnnexGlobal.reported_empty
#print axioms JsProof.Test262.AnnexGlobal.reported_assignment
#print axioms JsProof.Test262.AnnexGlobal.reported_diff
#print axioms JsProof.Test262.AnnexGlobal.Effects.fresh
#print axioms JsProof.Test262.AnnexGlobal.lex
#print axioms JsProof.Test262.AnnexGlobal.aliasVar
#print axioms JsProof.Test262.AnnexGlobal.fromFlags
#print axioms JsProof.Test262.AnnexGlobal.definition
#print axioms JsProof.Test262.AnnexGlobal.argument
#print axioms JsProof.Test262.AnnexGlobal.before
#print axioms JsProof.Test262.AnnexGlobal.after
#print axioms JsProof.Test262.AnnexGlobal.Request
#print axioms JsProof.Test262.AnnexGlobal.outer
#print axioms JsProof.Test262.AnnexGlobal.nested
#print axioms JsProof.Test262.AnnexGlobal.direct
#print axioms JsProof.Test262.AnnexGlobal.parse
#print axioms JsProof.Test262.AnnexGlobal.HostScripts
#print axioms JsProof.Test262.AnnexGlobal.Straight
#print axioms JsProof.Test262.AnnexGlobal.defined
#print axioms JsProof.Test262.AnnexGlobal.prior
#print axioms JsProof.Test262.AnnexGlobal.scripts
#print axioms JsProof.Test262.AnnexGlobal.straight
#print axioms JsProof.Test262.AnnexGlobal.parsed
#print axioms JsProof.Test262.AnnexGlobal.checkKind
#print axioms JsProof.Test262.AnnexGlobal.Accepted
#print axioms JsProof.Test262.AnnexGlobal.check_iff
#print axioms JsProof.Test262.AnnexGlobal.Pass
#print axioms JsProof.Test262.AnnexGlobal.pass_sloppy
#print axioms JsProof.Test262.AnnexGlobal.replay
#print axioms JsProof.Test262.AnnexGlobal.no_strict
#print axioms JsProof.Test262.AnnexGlobal.Pass.host
#print axioms JsProof.Test262.AnnexGlobal.Pass.completion
#print axioms JsProof.Test262.AnnexGlobal.Tests.fixedTransfer
#print axioms JsProof.Test262.AnnexGlobal.Tests.hiddenTransfer
#print axioms JsProof.Test262.AnnexGlobal.Tests.initialData
#print axioms JsProof.Test262.AnnexGlobal.Tests.hostGate
#print axioms JsProof.Test262.AnnexGlobal.Tests.directGate
#print axioms JsProof.Test262.AnnexGlobal.Tests.trailing
#print axioms JsProof.Test262.AnnexGlobal.Tests.restore
#print axioms JsProof.Test262.AnnexGlobal.Tests.middleExtra
#print axioms JsProof.Test262.AnnexGlobal.Tests.missingCall
#print axioms JsProof.Test262.AnnexGlobal.Tests.badFlags
#print axioms JsProof.Test262.AnnexGlobal.Tests.wrongValue
#print axioms JsProof.Test262.AnnexGlobal.Tests.injected
#print axioms JsProof.Test262.AnnexGlobal.Tests.mismatched
