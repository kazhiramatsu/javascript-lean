import Test262ArrowEnvironment
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ArrowEnvironment.Tests
open GeneratorMeta (ascii)

def accepts (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some p => check p
    | none => false
  | .error _ => false

def outer (body : String) := "function foo(){" ++ body ++ "}"
def thisProbe (arg : String) := "assert.sameValue(" ++ arg ++ ",this,'receiver');"
def valueProbe (v : String) := "assert.sameValue(foo()()," ++ v ++ ",'result');"
def globalWrite (rhs expected : String) :=
  "var a;" ++ outer ("eval('a=" ++ rhs ++ "');return ()=>a;") ++ valueProbe expected
def shadow (expected : String) :=
  outer "var a={a:7};with(a){return ()=>a;}" ++ valueProbe expected
def nested (body : String) :=
  outer ("return ()=>eval('" ++ body ++ "');") ++ thisProbe "eval('foo()()')"

example : accepts .sloppy (nested "this") = true := by kernel_rfl
example : accepts .both (globalWrite "3" "3") = true := by kernel_rfl

example : accepts .sloppy (outer "return eval('() => this');" ++ thisProbe "foo()()") = true :=
  by kernel_rfl
example : accepts .sloppy (shadow "7") = true := by kernel_rfl
example : accepts .sloppy (shadow "8") = false := by kernel_rfl
example : accepts .both (globalWrite "3" "4") = false := by kernel_rfl
example : accepts .sloppy (nested "foo()()") = false := by kernel_rfl
example : accepts .sloppy (nested "this;foo()") = false := by kernel_rfl
example : accepts .sloppy (outer "return eval('()\\n=>this');" ++ thisProbe "foo()()") =
    false := by kernel_rfl
example : accepts .sloppy (outer "return\n()=>eval('this');" ++ thisProbe "eval('foo()()')") =
    false := by kernel_rfl

def updateScript := "var af=_=>{foo=8;};af();"
def strictBody := "assert.throws(ReferenceError,function(){" ++ updateScript ++
  "});assert.sameValue(typeof foo,'undefined');"
def sloppyBody := updateScript ++ "assert.sameValue(foo,8);"

example : accepts .strict strictBody = true := by kernel_rfl
example : accepts .sloppy strictBody = false := by kernel_rfl
example : accepts .sloppy sloppyBody = true := by kernel_rfl
example : accepts .strict sloppyBody = false := by kernel_rfl
example : accepts .sloppy ("var yield=4;var f,paramValue;f=(x=yield)=>{paramValue=x;};" ++
  "f();assert.sameValue(paramValue,4);") = true := by kernel_rfl

example : (execute false (.nested (ascii "this") (ascii "foo()()"))) =
    some ⟨[.invoke,.receiver],false,EvalScopes.globalThis⟩ := by kernel_rfl
example : (execute true (.forbidden 5 [])) =
    some ⟨[],true,GeneratorMeta.str "undefined"⟩ := by kernel_rfl
example : execute false (.forbidden 5 []) = none := by kernel_rfl
example : execute true (.shadowed 4 4) = none := by kernel_rfl


end JsProof.Test262.ArrowEnvironment.Tests

#print axioms JsProof.Test262.ArrowEnvironment.Code
#print axioms JsProof.Test262.ArrowEnvironment.decodeTokens
#print axioms JsProof.Test262.ArrowEnvironment.decode
#print axioms JsProof.Test262.ArrowEnvironment.decoded
#print axioms JsProof.Test262.ArrowEnvironment.Body
#print axioms JsProof.Test262.ArrowEnvironment.Body.nameLength
#print axioms JsProof.Test262.ArrowEnvironment.Body.node
#print axioms JsProof.Test262.ArrowEnvironment.Arrow
#print axioms JsProof.Test262.ArrowEnvironment.World
#print axioms JsProof.Test262.ArrowEnvironment.World.restore
#print axioms JsProof.Test262.ArrowEnvironment.World.move
#print axioms JsProof.Test262.ArrowEnvironment.World.create
#print axioms JsProof.Test262.ArrowEnvironment.Arrow.activate
#print axioms JsProof.Test262.ArrowEnvironment.created
#print axioms JsProof.Test262.ArrowEnvironment.activate_after_exit
#print axioms JsProof.Test262.ArrowEnvironment.latest_value
#print axioms JsProof.Test262.ArrowEnvironment.World.read
#print axioms JsProof.Test262.ArrowEnvironment.Reads
#print axioms JsProof.Test262.ArrowEnvironment.reads_iff
#print axioms JsProof.Test262.ArrowEnvironment.World.readObject
#print axioms JsProof.Test262.ArrowEnvironment.readObject_iff
#print axioms JsProof.Test262.ArrowEnvironment.Step
#print axioms JsProof.Test262.ArrowEnvironment.entering
#print axioms JsProof.Test262.ArrowEnvironment.engine
#print axioms JsProof.Test262.ArrowEnvironment.direct
#print axioms JsProof.Test262.ArrowEnvironment.direct_iff
#print axioms JsProof.Test262.ArrowEnvironment.direct_step
#print axioms JsProof.Test262.ArrowEnvironment.literal
#print axioms JsProof.Test262.ArrowEnvironment.assignGlobal
#print axioms JsProof.Test262.ArrowEnvironment.assignGlobal_iff
#print axioms JsProof.Test262.ArrowEnvironment.localStep
#print axioms JsProof.Test262.ArrowEnvironment.eval_this
#print axioms JsProof.Test262.ArrowEnvironment.eval_arrow
#print axioms JsProof.Test262.ArrowEnvironment.errorObject
#print axioms JsProof.Test262.ArrowEnvironment.reference
#print axioms JsProof.Test262.ArrowEnvironment.unresolved
#print axioms JsProof.Test262.ArrowEnvironment.write
#print axioms JsProof.Test262.ArrowEnvironment.update
#print axioms JsProof.Test262.ArrowEnvironment.strict_missing
#print axioms JsProof.Test262.ArrowEnvironment.sloppy_missing
#print axioms JsProof.Test262.ArrowEnvironment.put
#print axioms JsProof.Test262.ArrowEnvironment.put_iff
#print axioms JsProof.Test262.ArrowEnvironment.defaultBody
#print axioms JsProof.Test262.ArrowEnvironment.defaultBody_iff
#print axioms JsProof.Test262.ArrowEnvironment.body
#print axioms JsProof.Test262.ArrowEnvironment.invoke
#print axioms JsProof.Test262.ArrowEnvironment.invoke_iff
#print axioms JsProof.Test262.ArrowEnvironment.reads_with
#print axioms JsProof.Test262.ArrowEnvironment.lexical_receiver
#print axioms JsProof.Test262.ArrowEnvironment.makeWith
#print axioms JsProof.Test262.ArrowEnvironment.makeWith_kept
#print axioms JsProof.Test262.ArrowEnvironment.Factory
#print axioms JsProof.Test262.ArrowEnvironment.factory
#print axioms JsProof.Test262.ArrowEnvironment.factoryRealm
#print axioms JsProof.Test262.ArrowEnvironment.ordinary
#print axioms JsProof.Test262.ArrowEnvironment.twice
#print axioms JsProof.Test262.ArrowEnvironment.ordinary_scope
#print axioms JsProof.Test262.ArrowEnvironment.twice_iff
#print axioms JsProof.Test262.ArrowEnvironment.callStep
#print axioms JsProof.Test262.ArrowEnvironment.nested_iff
#print axioms JsProof.Test262.ArrowEnvironment.write_captured
#print axioms JsProof.Test262.ArrowEnvironment.install
#print axioms JsProof.Test262.ArrowEnvironment.installed
#print axioms JsProof.Test262.ArrowEnvironment.callNamed
#print axioms JsProof.Test262.ArrowEnvironment.callback
#print axioms JsProof.Test262.ArrowEnvironment.runWrite
#print axioms JsProof.Test262.ArrowEnvironment.sloppy
#print axioms JsProof.Test262.ArrowEnvironment.missingTypeof
#print axioms JsProof.Test262.ArrowEnvironment.caught
#print axioms JsProof.Test262.ArrowEnvironment.checked_throw
#print axioms JsProof.Test262.ArrowEnvironment.created_global
#print axioms JsProof.Test262.ArrowEnvironment.parameter
#print axioms JsProof.Test262.ArrowEnvironment.Mode
#print axioms JsProof.Test262.ArrowEnvironment.Program
#print axioms JsProof.Test262.ArrowEnvironment.Program.mode
#print axioms JsProof.Test262.ArrowEnvironment.Report
#print axioms JsProof.Test262.ArrowEnvironment.Program.required
#print axioms JsProof.Test262.ArrowEnvironment.evaluate
#print axioms JsProof.Test262.ArrowEnvironment.observed
#print axioms JsProof.Test262.ArrowEnvironment.execute
#print axioms JsProof.Test262.ArrowEnvironment.execute_iff
#print axioms JsProof.Test262.ArrowEnvironment.two_calls
#print axioms JsProof.Test262.ArrowEnvironment.checked_reference
#print axioms JsProof.Test262.ArrowEnvironment.Effects
#print axioms JsProof.Test262.ArrowEnvironment.check
#print axioms JsProof.Test262.ArrowEnvironment.check_iff
#print axioms JsProof.Test262.ArrowEnvironment.lex
#print axioms JsProof.Test262.ArrowEnvironment.Read.call
#print axioms JsProof.Test262.ArrowEnvironment.Read.zero
#print axioms JsProof.Test262.ArrowEnvironment.Read.message
#print axioms JsProof.Test262.ArrowEnvironment.Read.twice
#print axioms JsProof.Test262.ArrowEnvironment.Read.returned
#print axioms JsProof.Test262.ArrowEnvironment.Read.nested
#print axioms JsProof.Test262.ArrowEnvironment.Read.assigned
#print axioms JsProof.Test262.ArrowEnvironment.Read.shadowed
#print axioms JsProof.Test262.ArrowEnvironment.Read.af
#print axioms JsProof.Test262.ArrowEnvironment.Read.implicit
#print axioms JsProof.Test262.ArrowEnvironment.Read.forbidden
#print axioms JsProof.Test262.ArrowEnvironment.Read.delayed
#print axioms JsProof.Test262.ArrowEnvironment.grammar
#print axioms JsProof.Test262.ArrowEnvironment.read
#print axioms JsProof.Test262.ArrowEnvironment.read_iff
#print axioms JsProof.Test262.ArrowEnvironment.Pass
#print axioms JsProof.Test262.ArrowEnvironment.pass
#print axioms JsProof.Test262.ArrowEnvironment.pass_both
#print axioms JsProof.Test262.ArrowEnvironment.replay
#print axioms JsProof.Test262.ArrowEnvironment.Pass.result
#print axioms JsProof.Test262.ArrowEnvironment.Pass.sloppy
#print axioms JsProof.Test262.ArrowEnvironment.Pass.strict
