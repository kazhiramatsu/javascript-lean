import Test262UriHooks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.UriHooks.Tests

open JsProof.Values

def inspect (s : String) : Bool :=
  match (lex s).toOption.bind parse with
  | none => false
  | some p => approved p

example : order ⟨some (.fail []),some (.text [])⟩ = [.string] := by kernel_rfl
example : order ⟨none,some .object⟩ = [.string,.inheritedNumber] := by kernel_rfl
example : order ⟨some .object,none⟩ = [.inheritedString] := by kernel_rfl
example : allocated ⟨some .object,some .object⟩ = 2 := by kernel_rfl
example : allocated ⟨some .object,some (.fail [75])⟩ = 0 := by kernel_rfl
example : inspect "var object={valueOf:function(){return \"%4D\"},toString:function(){return {}}};if(decodeURI(object)!==\"M\"){throw new Test262Error(\"oops\"+(decodeURI(object)));}" = true := by kernel_rfl
example : inspect "var object={valueOf:function(){return \"X\"}}\nif(decodeURI(object)!==\"[object Object]\"){throw new Test262Error(\"oops\"+(decodeURI(object)));}" = true := by kernel_rfl
example : inspect "try{var object={valueOf:function(){throw \"bad\"},toString:function(){return \"K\"}};if(decodeURI(object)!==\"K\"){throw new Test262Error(\"oops\"+(decodeURI(object)));}}catch(e){if(e===\"bad\"){throw new Test262Error(\"wrong\");}else{throw new Test262Error(\"other\"+(e));}}" = true := by kernel_rfl
example : inspect "try{var object={toString:function(){throw \"reason\"}};decodeURI(object);throw new Test262Error(\"oops\"+(decodeURI(object)));}catch(e){if(e!==\"reason\"){throw new Test262Error(\"type\"+(e));}}" = true := by kernel_rfl
example : inspect "try{var object={valueOf:function(){return {}},toString:function(){return {}}};decodeURI(object);throw new Test262Error(\"oops\"+(decodeURI(object)));}catch(e){if((e instanceof TypeError)!==true){throw new Test262Error(\"wrong\"+(e));}}" = true := by kernel_rfl
example : inspect "var object={toString:function(){return \"@\"}};if(encodeURIComponent(object)!==\"%40\"){throw new Test262Error(\"tag\"+(encodeURIComponent(object)));}" = true := by kernel_rfl
example : inspect "var object={valueOf:function(){return \"%4D\"},toString:function(){return {}}};if(decodeURI(object)!==\"N\"){throw new Test262Error(\"oops\"+(decodeURI(object)));}" = false := by kernel_rfl
example : inspect "var object={valueOf:function(){return \"%4D\"},toString:function(){return\n{}}};if(decodeURI(object)!==\"M\"){throw new Test262Error(\"oops\"+(decodeURI(object)));}" = false := by kernel_rfl
example : inspect "var object={valueOf:function(){return \"X\"}} if(decodeURI(object)!==\"[object Object]\"){throw new Test262Error(\"oops\"+(decodeURI(object)));}" = false := by kernel_rfl
example : inspect "var object={toString:function(){return \"X\"}}\nif(decodeURI(object)!==\"[object Object]\"){throw new Test262Error(\"oops\"+(decodeURI(object)));}" = false := by kernel_rfl
example : inspect "try{var object={valueOf:function(){throw\n\"bad\"},toString:function(){return \"K\"}};if(decodeURI(object)!==\"K\"){throw new Test262Error(\"oops\"+(decodeURI(object)));}}catch(e){if(e===\"bad\"){throw new Test262Error(\"wrong\");}else{throw new Test262Error(\"other\"+(e));}}" = false := by kernel_rfl
example : inspect "try{var object={valueOf:function(){throw \"bad\"},valueOf:function(){return \"K\"}};if(decodeURI(object)!==\"K\"){throw new Test262Error(\"oops\"+(decodeURI(object)));}}catch(e){if(e===\"bad\"){throw new Test262Error(\"wrong\");}else{throw new Test262Error(\"other\"+(e));}}" = false := by kernel_rfl
example : inspect "try{var object={toString:function(){throw \"false\"}};decodeURI(object);throw new Test262Error(\"oops\"+(decodeURI(object)));}catch(e){if(e!==\"reason\"){throw new Test262Error(\"type\"+(e));}}" = false := by kernel_rfl
example : inspect "try{var object={toString:function(){return \"reason\"}};decodeURI(object);throw new Test262Error(\"oops\"+(decodeURI(object)));}catch(e){if(e!==\"reason\"){throw new Test262Error(\"type\"+(e));}}" = false := by kernel_rfl
example : inspect "try{var object={valueOf:function(){return {}},toString:function(){return {}}};decodeURI(object);throw new Test262Error(\"oops\"+(decodeURI(object)));}catch(e){if((e instanceof URIError)!==true){throw new Test262Error(\"wrong\"+(e));}}" = false := by kernel_rfl
example : inspect "try{var object={valueOf:function(){return 'ok'},toString:function(){return {}}};decodeURI(object);throw new Test262Error(\"oops\"+(decodeURI(object)));}catch(e){if((e instanceof TypeError)!==true){throw new Test262Error(\"wrong\"+(e));}}" = false := by kernel_rfl
example : inspect "var object={toString:function(){return \"@\"}};if(encodeURI(object)!==\"%40\"){throw new Test262Error(\"tag\"+(encodeURIComponent(object)));}" = false := by kernel_rfl
example : inspect "var object={valueOf:function(){return \"%4D\"},toString:function(){return {}}};if(decodeURI(object)!==\"M\"){throw new Test262Error(\"oops\"+(decodeURI(object)));};" = false := by kernel_rfl
example : inspect "" = false := by kernel_rfl

end JsProof.Test262.UriHooks.Tests

#print axioms JsProof.Test262.UriHooks.Body
#print axioms JsProof.Test262.UriHooks.Methods
#print axioms JsProof.Test262.UriHooks.Call
#print axioms JsProof.Test262.UriHooks.EventLog
#print axioms JsProof.Test262.UriHooks.Memory
#print axioms JsProof.Test262.UriHooks.Answer
#print axioms JsProof.Test262.UriHooks.objectId
#print axioms JsProof.Test262.UriHooks.inheritedNumber
#print axioms JsProof.Test262.UriHooks.inheritedString
#print axioms JsProof.Test262.UriHooks.valueFn
#print axioms JsProof.Test262.UriHooks.stringFn
#print axioms JsProof.Test262.UriHooks.empty
#print axioms JsProof.Test262.UriHooks.root
#print axioms JsProof.Test262.UriHooks.install
#print axioms JsProof.Test262.UriHooks.Methods.literal
#print axioms JsProof.Test262.UriHooks.initial
#print axioms JsProof.Test262.UriHooks.record
#print axioms JsProof.Test262.UriHooks.Body.reply
#print axioms JsProof.Test262.UriHooks.inert
#print axioms JsProof.Test262.UriHooks.tags
#print axioms JsProof.Test262.UriHooks.dispatch
#print axioms JsProof.Test262.UriHooks.conversion
#print axioms JsProof.Test262.UriHooks.operations
#print axioms JsProof.Test262.UriHooks.receiver
#print axioms JsProof.Test262.UriHooks.fresh
#print axioms JsProof.Test262.UriHooks.inherited
#print axioms JsProof.Test262.UriHooks.order
#print axioms JsProof.Test262.UriHooks.allocated
#print axioms JsProof.Test262.UriHooks.trace
#print axioms JsProof.Test262.UriHooks.exact_trace
#print axioms JsProof.Test262.UriHooks.Converts
#print axioms JsProof.Test262.UriHooks.Converts.effects
#print axioms JsProof.Test262.UriHooks.throws_first
#print axioms JsProof.Test262.UriHooks.Claim
#print axioms JsProof.Test262.UriHooks.Trial
#print axioms JsProof.Test262.UriHooks.answer
#print axioms JsProof.Test262.UriHooks.Holds
#print axioms JsProof.Test262.UriHooks.answer_iff
#print axioms JsProof.Test262.UriHooks.attempt
#print axioms JsProof.Test262.UriHooks.attempt_iff
#print axioms JsProof.Test262.UriHooks.Converts.unique
#print axioms JsProof.Test262.UriHooks.accepts
#print axioms JsProof.Test262.UriHooks.Finished
#print axioms JsProof.Test262.UriHooks.accepts_iff
#print axioms JsProof.Test262.UriHooks.Finished.threw
#print axioms JsProof.Test262.UriHooks.Finished.denied
#print axioms JsProof.Test262.UriHooks.Program
#print axioms JsProof.Test262.UriHooks.approved
#print axioms JsProof.Test262.UriHooks.Effects
#print axioms JsProof.Test262.UriHooks.approved_iff
#print axioms JsProof.Test262.UriHooks.Read.expression
#print axioms JsProof.Test262.UriHooks.Read.hook
#print axioms JsProof.Test262.UriHooks.Read.methods
#print axioms JsProof.Test262.UriHooks.Read.declare
#print axioms JsProof.Test262.UriHooks.Read.call
#print axioms JsProof.Test262.UriHooks.Read.normal
#print axioms JsProof.Test262.UriHooks.Read.caught
#print axioms JsProof.Test262.UriHooks.Read.normalCatch
#print axioms JsProof.Test262.UriHooks.Read.abrupt
#print axioms JsProof.Test262.UriHooks.Read.trial
#print axioms JsProof.Test262.UriHooks.Read.sequence
#print axioms JsProof.Test262.UriHooks.lex
#print axioms JsProof.Test262.UriHooks.parse
#print axioms JsProof.Test262.UriHooks.Pass
#print axioms JsProof.Test262.UriHooks.verified
#print axioms JsProof.Test262.UriHooks.Pass.replay
#print axioms JsProof.Test262.UriHooks.Pass.traces
