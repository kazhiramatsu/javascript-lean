import Test262CompoundAccess
import Test262Reflexivity

/-!
Source controls isolate expression order, conversion order, an
incorrect exception constructor, short circuit and repeated key coercion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 2000000
set_option Elab.async false

#print axioms JsProof.Objects.Compound.Property.resolve
#print axioms JsProof.Objects.Compound.Property.read
#print axioms JsProof.Objects.Compound.Property.write
#print axioms JsProof.Objects.Compound.Property.resolve_iff
#print axioms JsProof.Objects.Compound.Property.read_iff
#print axioms JsProof.Objects.Compound.Property.write_iff
#print axioms JsProof.Objects.Compound.Property.getter
#print axioms JsProof.Objects.Compound.Property.key_before_null
#print axioms JsProof.Objects.Compound.Property.null_before_conversion
#print axioms JsProof.Objects.Compound.Property.converted_before_rhs
#print axioms JsProof.Objects.Compound.Property.same_reference
#print axioms JsProof.Test262.CompoundAccess.lexAll
#print axioms JsProof.Test262.CompoundAccess.parse
#print axioms JsProof.Test262.CompoundAccess.Program.both
#print axioms JsProof.Test262.CompoundAccess.toKey
#print axioms JsProof.Test262.CompoundAccess.exec_iff
#print axioms JsProof.Test262.CompoundAccess.success_iff
#print axioms JsProof.Test262.CompoundAccess.matches_iff
#print axioms JsProof.Test262.CompoundAccess.trial_iff
#print axioms JsProof.Test262.CompoundAccess.trials_iff
#print axioms JsProof.Test262.CompoundAccess.require_eq
#print axioms JsProof.Test262.CompoundAccess.observation_iff
#print axioms JsProof.Test262.CompoundAccess.repetition_iff
#print axioms JsProof.Test262.CompoundAccess.conversion_iff
#print axioms JsProof.Test262.CompoundAccess.checked_binary
#print axioms JsProof.Test262.CompoundAccess.run_iff
#print axioms JsProof.Test262.CompoundAccess.check_iff
#print axioms JsProof.Test262.CompoundAccess.Passed.unique
#print axioms JsProof.Test262.CompoundAccess.pass
#print axioms JsProof.Test262.CompoundAccess.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

def errors := "function DummyError(){}"
def trap (expected base prop : String) :=
  "assert.throws(" ++ expected ++ ",function(){var base=" ++ base ++
  ";var prop=" ++ prop ++ "; var expr=function(){throw new Test262Error('late');};base[prop] ^= expr();});"

def throwsDummy := "{toString:function(){throw new DummyError();}}"

theorem null_before_key : accepted (errors ++ trap "TypeError" "undefined" throwsDummy) = true := by kernel_rfl

theorem key_before_rhs : accepted (errors ++ trap "DummyError" "{}" throwsDummy) = true := by kernel_rfl

theorem different_constructor :
    accepted (errors ++ trap "DummyError" "{}" "{toString:function(){throw new Test262Error('other');}}") = false := by kernel_rfl

theorem newline :
    accepted (errors ++ trap "TypeError" "undefined" "{toString:function(){throw/*\n*/new DummyError();}}") = false := by kernel_rfl

def counted (expected : String) :=
  "var count=4;var prop={toString:function(){count++;return 'p';}};var base={p:11};base[prop]-=1;assert.sameValue(count," ++ expected ++ ");assert.sameValue(base.p,10);"

theorem retained_key : accepted (counted "5") = true := by kernel_rfl
theorem twice : accepted (counted "6") = false := by kernel_rfl

def twoCalls := errors ++ trap "TypeError" "null" throwsDummy ++
  "var count=6;var obj={};function incr(){return ++count;}" ++
  "assert.sameValue(obj[incr()]&&=incr(),undefined);assert.sameValue(obj[7],undefined);assert.sameValue(count,7);" ++
  "obj[8]=2;assert.sameValue(obj[incr()]&&=incr(),9);assert.sameValue(obj[8],9);assert.sameValue(count,9);"

theorem calls : accepted twoCalls = true := by kernel_rfl
end JsProof.Test262.CompoundAccess
