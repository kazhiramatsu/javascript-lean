import Test262LiteralWith
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.LiteralWith.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def maskSource (name kind : String) :=
  "var obj={attr:null,get [Symbol.unscopables](){throw new Test262Error();}};" ++
  "assert.throws(" ++ kind ++ ",function(){with(obj){({" ++ name ++ "});}},'mask');"

theorem blocked : test (maskSource "attr" "Test262Error") = true := by kernel_rfl
theorem wrong_name : test (maskSource "other" "Test262Error") = false := by kernel_rfl
theorem wrong_class : test (maskSource "attr" "TypeError") = false := by kernel_rfl

theorem genuine : test ("var p=new Proxy({}, {has:function(){throw new Test262Error();}});" ++
    "assert.throws(Test262Error,function(){with(p){({attr});}},'trap');") = true := by kernel_rfl
theorem wrong_trap : test ("var p=new Proxy({}, {get:function(){throw new Test262Error();}});" ++
    "assert.throws(Test262Error,function(){with(p){({attr});}},'trap');") = false := by kernel_rfl

theorem unsupported_not_error (s : ProxyWith.World) :
    (ProxyWith.catches .testError ProxyWith.unsupported).run s = none := rfl


end JsProof.Test262.LiteralWith.Tests

#print axioms JsProof.Test262.LiteralWith.append
#print axioms JsProof.Test262.LiteralWith.shorthand
#print axioms JsProof.Test262.LiteralWith.literal
#print axioms JsProof.Test262.LiteralWith.initialized
#print axioms JsProof.Test262.LiteralWith.wrote
#print axioms JsProof.Test262.LiteralWith.interrupted
#print axioms JsProof.Test262.LiteralWith.trap_abort
#print axioms JsProof.Test262.LiteralWith.mask_abort
#print axioms JsProof.Test262.LiteralWith.missing_no_mask
#print axioms JsProof.Test262.LiteralWith.Program
#print axioms JsProof.Test262.LiteralWith.Program.receiver
#print axioms JsProof.Test262.LiteralWith.Program.init
#print axioms JsProof.Test262.LiteralWith.Program.fault
#print axioms JsProof.Test262.LiteralWith.Program.history
#print axioms JsProof.Test262.LiteralWith.setup
#print axioms JsProof.Test262.LiteralWith.run
#print axioms JsProof.Test262.LiteralWith.Effect
#print axioms JsProof.Test262.LiteralWith.run_iff
#print axioms JsProof.Test262.LiteralWith.only_error
#print axioms JsProof.Test262.LiteralWith.still_empty
#print axioms JsProof.Test262.LiteralWith.proxy_installed
#print axioms JsProof.Test262.LiteralWith.mask_installed
#print axioms JsProof.Test262.LiteralWith.lex
#print axioms JsProof.Test262.LiteralWith.raises
#print axioms JsProof.Test262.LiteralWith.head
#print axioms JsProof.Test262.LiteralWith.parse
#print axioms JsProof.Test262.LiteralWith.check
#print axioms JsProof.Test262.LiteralWith.check_iff
#print axioms JsProof.Test262.LiteralWith.Pass
#print axioms JsProof.Test262.LiteralWith.pass_sloppy
#print axioms JsProof.Test262.LiteralWith.replay
#print axioms JsProof.Test262.LiteralWith.sloppy_only
#print axioms JsProof.Test262.LiteralWith.Tests.blocked
#print axioms JsProof.Test262.LiteralWith.Tests.wrong_name
#print axioms JsProof.Test262.LiteralWith.Tests.wrong_class
#print axioms JsProof.Test262.LiteralWith.Tests.genuine
#print axioms JsProof.Test262.LiteralWith.Tests.wrong_trap
#print axioms JsProof.Test262.LiteralWith.Tests.unsupported_not_error
