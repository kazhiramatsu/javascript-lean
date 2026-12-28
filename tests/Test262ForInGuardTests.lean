import Test262ForInGuard
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ForInGuard.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def invoke (ret want : String) :=
  "var x;for(x in function __func(){return" ++ ret ++
  "{a:false};}()){var __reached=x;};" ++
  "if(__reached!=='" ++ want ++ "'){throw new Test262Error('failed');}"

example : accepted (invoke " " "a") = true := by kernel_rfl
example : accepted (invoke "\n" "a") = false := by kernel_rfl
example : check (.count ⟨.null,.num 1,.undef⟩ names ⟨1,1,1⟩) = true := by kernel_rfl
example : accepted (invoke " " "b") = false := by kernel_rfl
example : accepted (invoke " " "a" ++ "x;") = false := by kernel_rfl
example : check (.count ⟨.null,.num 1,.undef⟩ names ⟨1,0,1⟩) = false := by kernel_rfl
example : check (.count ⟨.null,.num 1,.undef⟩
    ⟨GeneratorMeta.ascii "prop1",GeneratorMeta.ascii "hasOwnProperty",[]⟩
    ⟨1,0,0⟩) = true := by kernel_rfl

def guarded (source op : String) :=
  "try{for(__key in " ++ source ++ "){var key=__key;};}" ++
  "catch(e){throw new Test262Error('loop');}" ++
  "if(key" ++ op ++ "undefined){throw new Test262Error('assignment'+key);}"

example : accepted (guarded "undefined" "!==") = true := by kernel_rfl
example : accepted (guarded "null" "!==") = true := by kernel_rfl
example : accepted (guarded "null" "!=") = false := by kernel_rfl
example : accepted (guarded "null" "===") = false := by kernel_rfl
example : accepted (guarded "0" "!==") = false := by kernel_rfl
example : accepted (guarded "{a:0}" "!==") = false := by kernel_rfl

end JsProof.Test262.ForInGuard.Tests

#print axioms JsProof.Test262.ForInGuard.own
#print axioms JsProof.Test262.ForInGuard.count
#print axioms JsProof.Test262.ForInGuard.absent
#print axioms JsProof.Test262.ForInGuard.present
#print axioms JsProof.Test262.ForInGuard.tally
#print axioms JsProof.Test262.ForInGuard.recorded
#print axioms JsProof.Test262.ForInGuard.Triple
#print axioms JsProof.Test262.ForInGuard.observations
#print axioms JsProof.Test262.ForInGuard.holder
#print axioms JsProof.Test262.ForInGuard.method
#print axioms JsProof.Test262.ForInGuard.objectProto
#print axioms JsProof.Test262.ForInGuard.world
#print axioms JsProof.Test262.ForInGuard.callable
#print axioms JsProof.Test262.ForInGuard.collect
#print axioms JsProof.Test262.ForInGuard.summary
#print axioms JsProof.Test262.ForInGuard.names
#print axioms JsProof.Test262.ForInGuard.ownKeys
#print axioms JsProof.Test262.ForInGuard.emit
#print axioms JsProof.Test262.ForInGuard.walks
#print axioms JsProof.Test262.ForInGuard.all_three
#print axioms JsProof.Test262.ForInGuard.ne
#print axioms JsProof.Test262.ForInGuard.bitAnd
#print axioms JsProof.Test262.ForInGuard.piece
#print axioms JsProof.Test262.ForInGuard.scan
#print axioms JsProof.Test262.ForInGuard.lex
#print axioms JsProof.Test262.ForInGuard.testError
#print axioms JsProof.Test262.ForInGuard.bit_and
#print axioms JsProof.Test262.ForInGuard.inequality
#print axioms JsProof.Test262.ForInGuard.Nullish
#print axioms JsProof.Test262.ForInGuard.Nullish.input
#print axioms JsProof.Test262.ForInGuard.head
#print axioms JsProof.Test262.ForInGuard.hoisted
#print axioms JsProof.Test262.ForInGuard.skipped
#print axioms JsProof.Test262.ForInGuard.nullish
#print axioms JsProof.Test262.ForInGuard.invoked
#print axioms JsProof.Test262.ForInGuard.copied
#print axioms JsProof.Test262.ForInGuard.Program
#print axioms JsProof.Test262.ForInGuard.valid
#print axioms JsProof.Test262.ForInGuard.check
#print axioms JsProof.Test262.ForInGuard.Observed
#print axioms JsProof.Test262.ForInGuard.check_iff
#print axioms JsProof.Test262.ForInGuard.queryFor
#print axioms JsProof.Test262.ForInGuard.response
#print axioms JsProof.Test262.ForInGuard.readOwn
#print axioms JsProof.Test262.ForInGuard.readEmpty
#print axioms JsProof.Test262.ForInGuard.readInvoke
#print axioms JsProof.Test262.ForInGuard.parse
#print axioms JsProof.Test262.ForInGuard.Pass
#print axioms JsProof.Test262.ForInGuard.pass_both
#print axioms JsProof.Test262.ForInGuard.replay
#print axioms JsProof.Test262.ForInGuard.own_checked
