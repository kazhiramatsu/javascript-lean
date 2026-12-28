import Test262StaticArrow
import Test262StaticArrowUsing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.StaticArrow.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def inside (term : String) := "class C{static{" ++ term ++ "}}"

example : accepted (inside "(()=>{/* hidden */var await;});") = true := by kernel_rfl
example : accepted (inside "(()=>{var await;})();") = false := by kernel_rfl

def acceptedDraft (src : String) : Bool :=
  match StaticArrowUsing.lex src with
  | .ok ts => match StaticArrowUsing.parse ts with
    | some task => StaticArrowUsing.check task
    | none => false
  | .error _ => false

example : accepted (inside "(()/*\n*/=>{try{}catch(await){}});") = false := by kernel_rfl
example : accepted (inside "(()=>{try{}catch(await){}});let a;") = false := by kernel_rfl
example : accepted (inside "(()=>{const await;});") = false := by kernel_rfl
example : accepted (inside "(async()=>{let await;});") = false := by kernel_rfl
example : accepted (inside "class await{}") = false := by kernel_rfl
example : accepted (inside "try{}catch(await){}") = false := by kernel_rfl
example : accepted (inside "function await(){}") = false := by kernel_rfl

example : accepted (inside "(()=>{var [await]=[];});") = true := by kernel_rfl
example : accepted (inside "(()=>{var {await}={};});") = true := by kernel_rfl
example : accepted (inside "(()=>{var [await];});") = false := by kernel_rfl
example : accepted (inside "var {await}={};") = false := by kernel_rfl
example : accepted (inside "(async()=>{var [await]=[];});") = false := by kernel_rfl
example : accepted (inside "(()=>{var {await}={};})();") = false := by kernel_rfl
example : acceptedDraft (inside "(()=>{var {await}={};});") = false := by kernel_rfl
example : legal .module .ordinary .varArray = false := by kernel_rfl

example : acceptedDraft (inside "(()=>{using/*ok*/await=null;});") = true := by kernel_rfl
example : acceptedDraft (inside "(()=>{using/*\n*/await=null;});") = false := by kernel_rfl
example : acceptedDraft (inside "(()=>{var await;});") = false := by kernel_rfl
example : accepted (inside "(()=>{using await=null;});") = false := by kernel_rfl
example : legal .module .ordinary .catchParameter = false := by kernel_rfl
example : legal .script .ordinary .catchParameter = true := by kernel_rfl


example (h : Objects.Heap Unit) (b : Binding) :
    scriptEnd true (done h b) = .normal (GeneratorMeta.str "use strict") := rfl
example (h : Objects.Heap Unit) (b : Binding) :
    scriptEnd false (done h b) = .normal .undef := rfl
example :
    finishScript (appendValue (directive true) (.normal (some .undef))) = .normal .undef := rfl
example (x : V) :
    finishScript (appendValue (directive true) (.throwValue x)) = .throwValue x := rfl

end JsProof.Test262.StaticArrow.Tests

#print axioms JsProof.Test262.StaticArrow.appendValue
#print axioms JsProof.Test262.StaticArrow.finishScript
#print axioms JsProof.Test262.StaticArrow.directive
#print axioms JsProof.Test262.StaticArrow.scriptEnd
#print axioms JsProof.Test262.StaticArrow.expected
#print axioms JsProof.Test262.StaticArrow.empty_slot
#print axioms JsProof.Test262.StaticArrow.explicit_slot
#print axioms JsProof.Test262.StaticArrow.preserve_throw
#print axioms JsProof.Test262.StaticArrow.revealed
#print axioms JsProof.Test262.StaticArrow.Reading
#print axioms JsProof.Test262.StaticArrow.ObservedIn.reading
#print axioms JsProof.Test262.StaticArrow.Pass.reading
#print axioms JsProof.Test262.StaticArrowUsing.Pass.reading

#print axioms JsProof.Test262.StaticArrow.Binding
#print axioms JsProof.Test262.StaticArrow.Goal
#print axioms JsProof.Test262.StaticArrow.Zone
#print axioms JsProof.Test262.StaticArrow.Zone.awaitParam
#print axioms JsProof.Test262.StaticArrow.containsAwait
#print axioms JsProof.Test262.StaticArrow.identifier
#print axioms JsProof.Test262.StaticArrow.legal
#print axioms JsProof.Test262.StaticArrow.legal_iff
#print axioms JsProof.Test262.StaticArrow.direct_invalid
#print axioms JsProof.Test262.StaticArrow.module_invalid
#print axioms JsProof.Test262.StaticArrow.async_invalid
#print axioms JsProof.Test262.StaticArrow.Binding.draftOnly
#print axioms JsProof.Test262.StaticArrow.Program
#print axioms JsProof.Test262.StaticArrow.belongs
#print axioms JsProof.Test262.StaticArrow.disjoint
#print axioms JsProof.Test262.StaticArrow.shell
#print axioms JsProof.Test262.StaticArrow.proto
#print axioms JsProof.Test262.StaticArrow.constructorObject
#print axioms JsProof.Test262.StaticArrow.blockFunction
#print axioms JsProof.Test262.StaticArrow.arrowObject
#print axioms JsProof.Test262.StaticArrow.Layout
#print axioms JsProof.Test262.StaticArrow.attach
#print axioms JsProof.Test262.StaticArrow.links
#print axioms JsProof.Test262.StaticArrow.descriptor
#print axioms JsProof.Test262.StaticArrow.attach_preserves
#print axioms JsProof.Test262.StaticArrow.Static
#print axioms JsProof.Test262.StaticArrow.prepare
#print axioms JsProof.Test262.StaticArrow.Closure
#print axioms JsProof.Test262.StaticArrow.create
#print axioms JsProof.Test262.StaticArrow.graph
#print axioms JsProof.Test262.StaticArrow.prior_unchanged
#print axioms JsProof.Test262.StaticArrow.V
#print axioms JsProof.Test262.StaticArrow.Use
#print axioms JsProof.Test262.StaticArrow.Invoke
#print axioms JsProof.Test262.StaticArrow.evaluate
#print axioms JsProof.Test262.StaticArrow.initializer
#print axioms JsProof.Test262.StaticArrow.End
#print axioms JsProof.Test262.StaticArrow.declare
#print axioms JsProof.Test262.StaticArrow.done
#print axioms JsProof.Test262.StaticArrow.uncalled
#print axioms JsProof.Test262.StaticArrow.no_binding_on_throw
#print axioms JsProof.Test262.StaticArrow.independent
#print axioms JsProof.Test262.StaticArrow.ObservedIn
#print axioms JsProof.Test262.StaticArrow.checkIn
#print axioms JsProof.Test262.StaticArrow.checkIn_iff
#print axioms JsProof.Test262.StaticArrow.lex
#print axioms JsProof.Test262.StaticArrow.declaration
#print axioms JsProof.Test262.StaticArrow.statement
#print axioms JsProof.Test262.StaticArrow.read
#print axioms JsProof.Test262.StaticArrow.parseIn
#print axioms JsProof.Test262.StaticArrow.exclusive
#print axioms JsProof.Test262.StaticArrow.parse
#print axioms JsProof.Test262.StaticArrow.check
#print axioms JsProof.Test262.StaticArrow.Observed
#print axioms JsProof.Test262.StaticArrow.check_iff
#print axioms JsProof.Test262.StaticArrow.Pass
#print axioms JsProof.Test262.StaticArrow.pass_both
#print axioms JsProof.Test262.StaticArrow.replay
#print axioms JsProof.Test262.StaticArrowUsing.Program
#print axioms JsProof.Test262.StaticArrowUsing.lex
#print axioms JsProof.Test262.StaticArrowUsing.parse
#print axioms JsProof.Test262.StaticArrowUsing.check
#print axioms JsProof.Test262.StaticArrowUsing.Observed
#print axioms JsProof.Test262.StaticArrowUsing.check_iff
#print axioms JsProof.Test262.StaticArrowUsing.Pass
#print axioms JsProof.Test262.StaticArrowUsing.pass_both
#print axioms JsProof.Test262.StaticArrowUsing.replay
