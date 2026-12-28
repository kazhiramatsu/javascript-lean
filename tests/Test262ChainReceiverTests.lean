import Test262ChainReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ChainReceiver.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false


example : check ⟨.parent,true,false,false⟩ = true := by kernel_rfl
example : check ⟨.target,true,false,false⟩ = true := by kernel_rfl

example : check ⟨.parent,false,true,false⟩ = false := by kernel_rfl
example : check ⟨.target,false,true,false⟩ = false := by kernel_rfl

def baseBody := "called=false; context=this;"
def comparisons (a b : String) :=
  "assert(" ++ a ++ "===" ++ b ++ ");assert.sameValue(called,false);"

def fromParent (head : String) :=
  "let called=true;let context;class Base{method(){" ++ baseBody ++ "}}" ++
  "class Foo extends Base{method(){" ++ head ++ "?.();}}" ++
  "const foo=new Foo();foo.method();" ++ comparisons "foo" "context"

def byTarget (gap arguments : String) :=
  "const newTargetContext=(function(){return" ++ gap ++ "this;})();" ++
  "let called=true;let context=null;function Base(){" ++ baseBody ++ "}" ++
  "function Foo(blerg){new.target?.();}Reflect.construct(" ++ arguments ++ ");" ++
  comparisons "context" "newTargetContext"

example : accepts (fromParent "super.method") = true := by kernel_rfl
example : accepts (fromParent "this.method") = false := by kernel_rfl
example : accepts (fromParent "super") = false := by kernel_rfl
example : accepts (byTarget " " "Foo,[],Base") = true := by kernel_rfl
example : accepts (byTarget " " "Base,[],Foo") = false := by kernel_rfl
example : accepts (byTarget " " "Foo,[123],Base") = false := by kernel_rfl
example : accepts (byTarget "/*\n*/" "Foo,[],Base") = false := by kernel_rfl
example : accepts (byTarget " " "Foo,[],Base" ++ "context=null;") = false := by kernel_rfl


end JsProof.Test262.ChainReceiver.Tests

#print axioms JsProof.Test262.ChainReceiver.save
#print axioms JsProof.Test262.ChainReceiver.saved
#print axioms JsProof.Test262.ChainReceiver.Handler
#print axioms JsProof.Test262.ChainReceiver.ops
#print axioms JsProof.Test262.ChainReceiver.blank
#print axioms JsProof.Test262.ChainReceiver.blank_call
#print axioms JsProof.Test262.ChainReceiver.constant
#print axioms JsProof.Test262.ChainReceiver.inherited
#print axioms JsProof.Test262.ChainReceiver.reference
#print axioms JsProof.Test262.ChainReceiver.inherited_call
#print axioms JsProof.Test262.ChainReceiver.inherited_missing
#print axioms JsProof.Test262.ChainReceiver.Parent.add
#print axioms JsProof.Test262.ChainReceiver.Parent.added
#print axioms JsProof.Test262.ChainReceiver.Parent.heritage
#print axioms JsProof.Test262.ChainReceiver.Parent.derive
#print axioms JsProof.Test262.ChainReceiver.Parent.derived
#print axioms JsProof.Test262.ChainReceiver.Parent.Hierarchy
#print axioms JsProof.Test262.ChainReceiver.Parent.setup
#print axioms JsProof.Test262.ChainReceiver.Parent.Built
#print axioms JsProof.Test262.ChainReceiver.Parent.setup_iff
#print axioms JsProof.Test262.ChainReceiver.Parent.Hierarchy.classOf
#print axioms JsProof.Test262.ChainReceiver.Parent.constructed
#print axioms JsProof.Test262.ChainReceiver.Parent.baseBody
#print axioms JsProof.Test262.ChainReceiver.Parent.childBody
#print axioms JsProof.Test262.ChainReceiver.Parent.dispatch
#print axioms JsProof.Test262.ChainReceiver.Parent.through_parent
#print axioms JsProof.Test262.ChainReceiver.Parent.separate_bases
#print axioms JsProof.Test262.ChainReceiver.Parent.client
#print axioms JsProof.Test262.ChainReceiver.Parent.Executed
#print axioms JsProof.Test262.ChainReceiver.Parent.client_iff
#print axioms JsProof.Test262.ChainReceiver.Target.direct
#print axioms JsProof.Test262.ChainReceiver.Target.iife
#print axioms JsProof.Test262.ChainReceiver.Target.ordinaryCall
#print axioms JsProof.Test262.ChainReceiver.Target.capture
#print axioms JsProof.Test262.ChainReceiver.Target.expression
#print axioms JsProof.Test262.ChainReceiver.Target.without_new
#print axioms JsProof.Test262.ChainReceiver.Target.same_this
#print axioms JsProof.Test262.ChainReceiver.Target.mode_difference
#print axioms JsProof.Test262.ChainReceiver.Target.Frame
#print axioms JsProof.Test262.ChainReceiver.Target.body
#print axioms JsProof.Test262.ChainReceiver.Target.calls
#print axioms JsProof.Test262.ChainReceiver.Target.build
#print axioms JsProof.Test262.ChainReceiver.Target.from_newTarget
#print axioms JsProof.Test262.ChainReceiver.Target.setup
#print axioms JsProof.Test262.ChainReceiver.Target.role
#print axioms JsProof.Test262.ChainReceiver.Target.gate
#print axioms JsProof.Test262.ChainReceiver.Target.Ready
#print axioms JsProof.Test262.ChainReceiver.Target.gate_iff
#print axioms JsProof.Test262.ChainReceiver.Target.Ready.empty
#print axioms JsProof.Test262.ChainReceiver.Target.client
#print axioms JsProof.Test262.ChainReceiver.Target.Executed
#print axioms JsProof.Test262.ChainReceiver.Target.client_iff
#print axioms JsProof.Test262.ChainReceiver.Kind
#print axioms JsProof.Test262.ChainReceiver.Program
#print axioms JsProof.Test262.ChainReceiver.execute
#print axioms JsProof.Test262.ChainReceiver.Executed
#print axioms JsProof.Test262.ChainReceiver.execute_iff
#print axioms JsProof.Test262.ChainReceiver.comparison
#print axioms JsProof.Test262.ChainReceiver.observed
#print axioms JsProof.Test262.ChainReceiver.Checked
#print axioms JsProof.Test262.ChainReceiver.observed_iff
#print axioms JsProof.Test262.ChainReceiver.Effects
#print axioms JsProof.Test262.ChainReceiver.checkFor
#print axioms JsProof.Test262.ChainReceiver.checkFor_iff
#print axioms JsProof.Test262.ChainReceiver.check
#print axioms JsProof.Test262.ChainReceiver.check_iff
#print axioms JsProof.Test262.ChainReceiver.contexts
#print axioms JsProof.Test262.ChainReceiver.lex
#print axioms JsProof.Test262.ChainReceiver.Read.declare
#print axioms JsProof.Test262.ChainReceiver.Read.body
#print axioms JsProof.Test262.ChainReceiver.Read.assertions
#print axioms JsProof.Test262.ChainReceiver.Read.parent
#print axioms JsProof.Test262.ChainReceiver.Read.target
#print axioms JsProof.Test262.ChainReceiver.Read.script
#print axioms JsProof.Test262.ChainReceiver.parse
#print axioms JsProof.Test262.ChainReceiver.parse_iff
#print axioms JsProof.Test262.ChainReceiver.Pass
#print axioms JsProof.Test262.ChainReceiver.pass_both
#print axioms JsProof.Test262.ChainReceiver.replay
#print axioms JsProof.Test262.ChainReceiver.Pass.effects
