import Test262SmTargetDefaults
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTargetDefaults.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

def sample : Checked :=
  ⟨⟨"G","x","y"⟩,GeneratorMeta.ascii "function G(x,/*saved*/y=new.target){assert.sameValue(y,x);}"⟩
example : decode (wrapped sample) = some sample := by kernel_rfl
example : reflect false sample = none := by kernel_rfl
example : reflect true sample = some sample.source := by kernel_rfl
example : decode sample.source = none := by kernel_rfl
example : defaultValue (constructed 4 15) [] (.object 9) = some (.object 9) := by kernel_rfl
example : defaultValue (invoked false 7) [some (constructed 4 9)] .undef = some .undef := by kernel_rfl

example : inspect "function F(a, /* keep */ z=new.target){assert.sameValue(z,a);}new F(F);F(undefined);let J=eval(\"(\"+F.toString()+\")\");new J(J);J(undefined);\nfunction W(){function R(a, /* keep */ z=new.target){assert.sameValue(z,a);}new R(R);R(undefined);let C=eval(\"(\"+R.toString()+\")\");new C(C);C(undefined);}W();new W();" = some true := by kernel_rfl
example : inspect "function F(a, /* keep */ z=new.target){assert.sameValue(z,a);}new F(F);F(undefined);let J=eval(\"(\"+F.toString()+\")\");new J(J);J(undefined);\nfunction W(){function R(a, /* keep */ z=new.target){assert.sameValue(z,a);}new R(R);R(undefined);let C=eval(\"(\"+R.toString()+\")\");new C(undefined);C(undefined);}W();new W();" = some false := by kernel_rfl
example : inspect "function F(a, /* keep */ z=new.target){assert.sameValue(z,a);}new F(F);F(undefined);let J=eval(\"(\"+F.toString()+\")\");new J(J);J(undefined);\nfunction W(){function R(a, /* keep */ z=new.target){assert.sameValue(z,a);}new R(R);R(R);let C=eval(\"(\"+R.toString()+\")\");new C(C);C(undefined);}W();new W();" = some false := by kernel_rfl
example : inspect "function F(a, /* keep */ a=new.target){assert.sameValue(z,a);}new F(F);F(undefined);let J=eval(\"(\"+F.toString()+\")\");new J(J);J(undefined);\nfunction W(){function R(a, /* keep */ z=new.target){assert.sameValue(z,a);}new R(R);R(undefined);let C=eval(\"(\"+R.toString()+\")\");new C(C);C(undefined);}W();new W();" = none := by kernel_rfl
example : inspect "function F(a, /* keep */ z=null){assert.sameValue(z,a);}new F(F);F(undefined);let J=eval(\"(\"+F.toString()+\")\");new J(J);J(undefined);\nfunction W(){function R(a, /* keep */ z=new.target){assert.sameValue(z,a);}new R(R);R(undefined);let C=eval(\"(\"+R.toString()+\")\");new C(C);C(undefined);}W();new W();" = none := by kernel_rfl
example : inspect "function F(a, /* keep */ z=new.target){assert.sameValue(z,a);}new F(F);F(undefined);let J=eval(\"(\"+W.toString()+\")\");new J(J);J(undefined);\nfunction W(){function R(a, /* keep */ z=new.target){assert.sameValue(z,a);}new R(R);R(undefined);let C=eval(\"(\"+R.toString()+\")\");new C(C);C(undefined);}W();new W();" = none := by kernel_rfl
example : inspect "function F(a, /* keep */ z=new.target){assert.sameValue(z,a);}new F(F);F(undefined);let F=eval(\"(\"+F.toString()+\")\");new J(J);J(undefined);\nfunction W(){function R(a, /* keep */ z=new.target){assert.sameValue(z,a);}new R(R);R(undefined);let C=eval(\"(\"+R.toString()+\")\");new C(C);C(undefined);}W();new W();" = none := by kernel_rfl
example : inspect "function F(a, /* keep */ z=new.target){assert.sameValue(z,a);}new F(F);F(undefined);let J=eval(\"(\"+F.toString()+\")\");new J(J);J(undefined);\nfunction W(){function R(a, /* keep */ z=new.target){assert.sameValue(z,a);}new R(R);R(undefined);let C=eval(\"(\"+R.toString()+\")\");new C(R);C(undefined);}W();new W();" = none := by kernel_rfl
example : inspect "function F(a, /* keep */ z=new.target){assert.sameValue(z,a);}new F(F,null);F(undefined);let J=eval(\"(\"+F.toString()+\")\");new J(J);J(undefined);\nfunction W(){function R(a, /* keep */ z=new.target){assert.sameValue(z,a);}new R(R);R(undefined);let C=eval(\"(\"+R.toString()+\")\");new C(C);C(undefined);}W();new W();" = none := by kernel_rfl
example : inspect "function F(a, /* keep */ z=new.target){assert.sameValue(z,a);}new F(F);F(undefined);let J=eval(\"(\"+F.toString()+\")\");new J(J);J(undefined);\nfunction W(){function R(a, /* keep */ z=new.target){assert.sameValue(z,a);}new R(R);R(undefined);let C=eval(\"(\"+R.toString()+\")\");new C(C);C(undefined);}W();new W();W();" = none := by kernel_rfl

end JsProof.Test262.SmTargetDefaults.Tests

#print axioms JsProof.Test262.SmTargetDefaults.lex
#print axioms JsProof.Test262.SmTargetDefaults.name
#print axioms JsProof.Test262.SmTargetDefaults.Signature
#print axioms JsProof.Test262.SmTargetDefaults.Checked
#print axioms JsProof.Test262.SmTargetDefaults.definition
#print axioms JsProof.Test262.SmTargetDefaults.extract
#print axioms JsProof.Test262.SmTargetDefaults.Captured
#print axioms JsProof.Test262.SmTargetDefaults.extract_iff
#print axioms JsProof.Test262.SmTargetDefaults.Captured.spelling
#print axioms JsProof.Test262.SmTargetDefaults.Uses
#print axioms JsProof.Test262.SmTargetDefaults.Group
#print axioms JsProof.Test262.SmTargetDefaults.Program
#print axioms JsProof.Test262.SmTargetDefaults.arg
#print axioms JsProof.Test262.SmTargetDefaults.uses
#print axioms JsProof.Test262.SmTargetDefaults.rest
#print axioms JsProof.Test262.SmTargetDefaults.group
#print axioms JsProof.Test262.SmTargetDefaults.parse
#print axioms JsProof.Test262.SmTargetDefaults.found
#print axioms JsProof.Test262.SmTargetDefaults.Occurs
#print axioms JsProof.Test262.SmTargetDefaults.members
#print axioms JsProof.Test262.SmTargetDefaults.wrapped
#print axioms JsProof.Test262.SmTargetDefaults.expression
#print axioms JsProof.Test262.SmTargetDefaults.decode
#print axioms JsProof.Test262.SmTargetDefaults.Parsed
#print axioms JsProof.Test262.SmTargetDefaults.passed
#print axioms JsProof.Test262.SmTargetDefaults.decode_iff
#print axioms JsProof.Test262.SmTargetDefaults.parent
#print axioms JsProof.Test262.SmTargetDefaults.display
#print axioms JsProof.Test262.SmTargetDefaults.initial
#print axioms JsProof.Test262.SmTargetDefaults.Ready
#print axioms JsProof.Test262.SmTargetDefaults.ready
#print axioms JsProof.Test262.SmTargetDefaults.Extends
#print axioms JsProof.Test262.SmTargetDefaults.Extends.trans
#print axioms JsProof.Test262.SmTargetDefaults.extends_alloc
#print axioms JsProof.Test262.SmTargetDefaults.Ready.kept
#print axioms JsProof.Test262.SmTargetDefaults.Active
#print axioms JsProof.Test262.SmTargetDefaults.Made
#print axioms JsProof.Test262.SmTargetDefaults.made
#print axioms JsProof.Test262.SmTargetDefaults.Active.kept
#print axioms JsProof.Test262.SmTargetDefaults.Active.prototype
#print axioms JsProof.Test262.SmTargetDefaults.Active.toString
#print axioms JsProof.Test262.SmTargetDefaults.Made.distinct
#print axioms JsProof.Test262.SmTargetDefaults.defaultValue
#print axioms JsProof.Test262.SmTargetDefaults.missing
#print axioms JsProof.Test262.SmTargetDefaults.supplied
#print axioms JsProof.Test262.SmTargetDefaults.bound
#print axioms JsProof.Test262.SmTargetDefaults.bindings
#print axioms JsProof.Test262.SmTargetDefaults.reference
#print axioms JsProof.Test262.SmTargetDefaults.activation
#print axioms JsProof.Test262.SmTargetDefaults.Passed
#print axioms JsProof.Test262.SmTargetDefaults.passed_iff
#print axioms JsProof.Test262.SmTargetDefaults.receiver
#print axioms JsProof.Test262.SmTargetDefaults.Uses.ok
#print axioms JsProof.Test262.SmTargetDefaults.Pair
#print axioms JsProof.Test262.SmTargetDefaults.Pair.extended
#print axioms JsProof.Test262.SmTargetDefaults.pair_iff
#print axioms JsProof.Test262.SmTargetDefaults.reflect
#print axioms JsProof.Test262.SmTargetDefaults.reflected
#print axioms JsProof.Test262.SmTargetDefaults.hidden_source
#print axioms JsProof.Test262.SmTargetDefaults.engine
#print axioms JsProof.Test262.SmTargetDefaults.Copy
#print axioms JsProof.Test262.SmTargetDefaults.copy_iff
#print axioms JsProof.Test262.SmTargetDefaults.disabled
#print axioms JsProof.Test262.SmTargetDefaults.Group.ok
#print axioms JsProof.Test262.SmTargetDefaults.Round
#print axioms JsProof.Test262.SmTargetDefaults.Round.extended
#print axioms JsProof.Test262.SmTargetDefaults.round_iff
#print axioms JsProof.Test262.SmTargetDefaults.Scope
#print axioms JsProof.Test262.SmTargetDefaults.Scope.extended
#print axioms JsProof.Test262.SmTargetDefaults.scope_iff
#print axioms JsProof.Test262.SmTargetDefaults.invoked
#print axioms JsProof.Test262.SmTargetDefaults.constructed
#print axioms JsProof.Test262.SmTargetDefaults.independent
#print axioms JsProof.Test262.SmTargetDefaults.Nested
#print axioms JsProof.Test262.SmTargetDefaults.nested_iff
#print axioms JsProof.Test262.SmTargetDefaults.Nested.result
#print axioms JsProof.Test262.SmTargetDefaults.Nested.distinct
#print axioms JsProof.Test262.SmTargetDefaults.approved
#print axioms JsProof.Test262.SmTargetDefaults.Runs
#print axioms JsProof.Test262.SmTargetDefaults.approved_iff
#print axioms JsProof.Test262.SmTargetDefaults.Pass
#print axioms JsProof.Test262.SmTargetDefaults.verified
#print axioms JsProof.Test262.SmTargetDefaults.Pass.replay
#print axioms JsProof.Test262.SmTargetDefaults.Pass.sources
