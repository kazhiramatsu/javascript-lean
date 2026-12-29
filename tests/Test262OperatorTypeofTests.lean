import Test262OperatorTypeof
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.OperatorTypeof.Tests

def test (s : String) (allow := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check allow p


theorem boxed_and_raw : test
    "assert.sameValue(typeof BigInt(2),'bigint','n');assert.sameValue(typeof Object(0n),'object','w');" = true := by kernel_rfl

theorem word_boundary :
    test "assert.sameValue(typeof 0nfoo,'bigint','tail');" = false := by kernel_rfl

theorem wrong_box :
    test "assert.sameValue(typeof Object(BigInt(0n)),'bigint','wrong');" = false := by kernel_rfl

theorem objects : test
    "assert.sameValue(typeof new Array(),'object','a');assert.sameValue(typeof new RegExp(),'object','b');assert.sameValue(typeof new Date(0),'object','c');" =
    true := by kernel_rfl

theorem clock : test
    "assert.sameValue(typeof Date(),'string','clock');assert.sameValue(typeof Math.exp,'function','math');" = true := by kernel_rfl

theorem regex :
    test "assert.sameValue(typeof RegExp('0').exec('xyz'),'object','no match');" = true := by kernel_rfl

theorem matching :
    test "assert.sameValue(typeof RegExp('0').exec('0'),'object','requires a miss');" = false := by kernel_rfl

def dynamicCase :=
  "assert.sameValue(typeof new Function(),'function','construct');assert.sameValue(typeof Function(),'function','call');"

theorem dynamic_only : test dynamicCase true = true := by kernel_rfl
theorem no_code : test dynamicCase = false := by kernel_rfl
theorem nonempty_body :
    test "assert.sameValue(typeof Function('return 0'),'function','x');" true = false := by kernel_rfl

def proxyCase (ty : String) :=
  "assert.sameValue(typeof new Proxy(function(){},{}),'function');" ++
  "assert.sameValue(typeof new Proxy({},{}),'object');" ++
  "const rp1=Proxy.revocable(function(){},{});rp1.revoke();assert.sameValue(typeof rp1.proxy,'" ++ ty ++ "');" ++
  "const rp2=Proxy.revocable({},{});rp2.revoke();assert.sameValue(typeof rp2.proxy,'object');"

theorem after : test (proxyCase "function") = true := by kernel_rfl
theorem altered : test (proxyCase "object") = false := by kernel_rfl
theorem suffix : test (proxyCase "function" ++ "arbitrary();") = false := by kernel_rfl

end JsProof.Test262.OperatorTypeof.Tests

#print axioms JsProof.Test262.OperatorTypeof.Proxy.op
#print axioms JsProof.Test262.OperatorTypeof.Proxy.observe
#print axioms JsProof.Test262.OperatorTypeof.Proxy.observe_shape
#print axioms JsProof.Test262.OperatorTypeof.Proxy.after_revoke
#print axioms JsProof.Test262.OperatorTypeof.Proxy.fresh
#print axioms JsProof.Test262.OperatorTypeof.Proxy.through
#print axioms JsProof.Test262.OperatorTypeof.Proxy.Through
#print axioms JsProof.Test262.OperatorTypeof.Proxy.through_iff
#print axioms JsProof.Test262.OperatorTypeof.Proxy.Trial
#print axioms JsProof.Test262.OperatorTypeof.Proxy.Plan
#print axioms JsProof.Test262.OperatorTypeof.Proxy.check
#print axioms JsProof.Test262.OperatorTypeof.Proxy.run
#print axioms JsProof.Test262.OperatorTypeof.Proxy.Ran
#print axioms JsProof.Test262.OperatorTypeof.Proxy.run_iff
#print axioms JsProof.Test262.OperatorTypeof.global
#print axioms JsProof.Test262.OperatorTypeof.aliases
#print axioms JsProof.Test262.OperatorTypeof.math
#print axioms JsProof.Test262.OperatorTypeof.proto
#print axioms JsProof.Test262.OperatorTypeof.initial
#print axioms JsProof.Test262.OperatorTypeof.calls
#print axioms JsProof.Test262.OperatorTypeof.home
#print axioms JsProof.Test262.OperatorTypeof.selected
#print axioms JsProof.Test262.OperatorTypeof.Big
#print axioms JsProof.Test262.OperatorTypeof.Big.value
#print axioms JsProof.Test262.OperatorTypeof.fromBig
#print axioms JsProof.Test262.OperatorTypeof.fromNumber
#print axioms JsProof.Test262.OperatorTypeof.big
#print axioms JsProof.Test262.OperatorTypeof.boxed
#print axioms JsProof.Test262.OperatorTypeof.compile
#print axioms JsProof.Test262.OperatorTypeof.both_forms
#print axioms JsProof.Test262.OperatorTypeof.empty_body
#print axioms JsProof.Test262.OperatorTypeof.generated
#print axioms JsProof.Test262.OperatorTypeof.miss
#print axioms JsProof.Test262.OperatorTypeof.miss_sound
#print axioms JsProof.Test262.OperatorTypeof.digit_miss
#print axioms JsProof.Test262.OperatorTypeof.Constructor
#print axioms JsProof.Test262.OperatorTypeof.Constructor.name
#print axioms JsProof.Test262.OperatorTypeof.Constructor.prototype
#print axioms JsProof.Test262.OperatorTypeof.allocateInstance
#print axioms JsProof.Test262.OperatorTypeof.construct
#print axioms JsProof.Test262.OperatorTypeof.constructed
#print axioms JsProof.Test262.OperatorTypeof.Expr
#print axioms JsProof.Test262.OperatorTypeof.Expr.dynamic
#print axioms JsProof.Test262.OperatorTypeof.eval
#print axioms JsProof.Test262.OperatorTypeof.observe
#print axioms JsProof.Test262.OperatorTypeof.Observed
#print axioms JsProof.Test262.OperatorTypeof.observe_iff
#print axioms JsProof.Test262.OperatorTypeof.clock_irrelevant
#print axioms JsProof.Test262.OperatorTypeof.Site
#print axioms JsProof.Test262.OperatorTypeof.Site.value
#print axioms JsProof.Test262.OperatorTypeof.Clock
#print axioms JsProof.Test262.OperatorTypeof.Series
#print axioms JsProof.Test262.OperatorTypeof.run
#print axioms JsProof.Test262.OperatorTypeof.run_iff
#print axioms JsProof.Test262.OperatorTypeof.same_end
#print axioms JsProof.Test262.OperatorTypeof.split
#print axioms JsProof.Test262.OperatorTypeof.Program
#print axioms JsProof.Test262.OperatorTypeof.Program.dynamic
#print axioms JsProof.Test262.OperatorTypeof.check
#print axioms JsProof.Test262.OperatorTypeof.Verified
#print axioms JsProof.Test262.OperatorTypeof.check_iff
#print axioms JsProof.Test262.OperatorTypeof.Tokens
#print axioms JsProof.Test262.OperatorTypeof.part
#print axioms JsProof.Test262.OperatorTypeof.lex
#print axioms JsProof.Test262.OperatorTypeof.Read.begin
#print axioms JsProof.Test262.OperatorTypeof.Read.big
#print axioms JsProof.Test262.OperatorTypeof.Read.constructor
#print axioms JsProof.Test262.OperatorTypeof.Read.construct
#print axioms JsProof.Test262.OperatorTypeof.Read.names
#print axioms JsProof.Test262.OperatorTypeof.Read.expr
#print axioms JsProof.Test262.OperatorTypeof.Read.site
#print axioms JsProof.Test262.OperatorTypeof.Read.series
#print axioms JsProof.Test262.OperatorTypeof.Read.target
#print axioms JsProof.Test262.OperatorTypeof.Read.finish
#print axioms JsProof.Test262.OperatorTypeof.Read.fresh
#print axioms JsProof.Test262.OperatorTypeof.Read.cancelled
#print axioms JsProof.Test262.OperatorTypeof.Read.proxy
#print axioms JsProof.Test262.OperatorTypeof.parse
#print axioms JsProof.Test262.OperatorTypeof.Pass
#print axioms JsProof.Test262.OperatorTypeof.pass_both
#print axioms JsProof.Test262.OperatorTypeof.replay
#print axioms JsProof.Test262.OperatorTypeof.gated
#print axioms JsProof.Test262.OperatorTypeof.exclusive
#print axioms JsProof.Test262.OperatorTypeof.ordinary
#print axioms JsProof.Test262.OperatorTypeof.Tests.boxed_and_raw
#print axioms JsProof.Test262.OperatorTypeof.Tests.word_boundary
#print axioms JsProof.Test262.OperatorTypeof.Tests.wrong_box
#print axioms JsProof.Test262.OperatorTypeof.Tests.objects
#print axioms JsProof.Test262.OperatorTypeof.Tests.clock
#print axioms JsProof.Test262.OperatorTypeof.Tests.regex
#print axioms JsProof.Test262.OperatorTypeof.Tests.matching
#print axioms JsProof.Test262.OperatorTypeof.Tests.dynamic_only
#print axioms JsProof.Test262.OperatorTypeof.Tests.no_code
#print axioms JsProof.Test262.OperatorTypeof.Tests.nonempty_body
#print axioms JsProof.Test262.OperatorTypeof.Tests.after
#print axioms JsProof.Test262.OperatorTypeof.Tests.altered
#print axioms JsProof.Test262.OperatorTypeof.Tests.suffix
