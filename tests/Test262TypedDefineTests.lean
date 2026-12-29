import Test262TypedDefine
import Test262Reflexivity

/-!
Direct controls for descriptor probes, ordinary numeric-looking names and the fixed roster.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Classified Sample Prepared)
open TypedArraySetup (Request Built tracks factories)
open KeyedTable.Read (take word datum text Reader Atom)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish)
open TypedWindow (Environment)
open DescriptorScripts (Probe)


set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedDefine.lexAll
#print axioms JsProof.Test262.TypedDefine.parse
#print axioms JsProof.Test262.TypedDefine.verify
#print axioms JsProof.Test262.TypedDefine.converted
#print axioms JsProof.Test262.TypedDefine.known
#print axioms JsProof.Test262.TypedDefine.classified
#print axioms JsProof.Test262.TypedDefine.not_index
#print axioms JsProof.Test262.TypedDefine.slot
#print axioms JsProof.Test262.TypedDefine.nonnumeric
#print axioms JsProof.Test262.TypedDefine.eligible
#print axioms JsProof.Test262.TypedDefine.valid
#print axioms JsProof.Test262.TypedDefine.defined
#print axioms JsProof.Test262.TypedDefine.probed
#print axioms JsProof.Test262.TypedDefine.requires_fixed
#print axioms JsProof.Test262.TypedDefine.steps_iff
#print axioms JsProof.Test262.TypedDefine.prepared
#print axioms JsProof.Test262.TypedDefine.projected
#print axioms JsProof.Test262.TypedDefine.empty
#print axioms JsProof.Test262.TypedDefine.observed
#print axioms JsProof.Test262.TypedDefine.each
#print axioms JsProof.Test262.TypedDefine.repeated
#print axioms JsProof.Test262.TypedDefine.verified
#print axioms JsProof.Test262.TypedDefine.passBoth

def probe (a : Area) (s : String) := match lexAll s with
  | .ok ts => (parse a ts).any (verify a)
  | _ => false

def fixture (expected gate : String) := "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([42,43]));Object.preventExtensions(sample);assert.sameValue(Reflect.defineProperty(sample,'foo',{value:42})," ++ expected ++ ",'locked');assert.sameValue(Reflect.getOwnPropertyDescriptor(sample,'foo'),undefined);var s=Symbol('1');assert.sameValue(Reflect.defineProperty(sample,s,{value:42}),false);assert.sameValue(Reflect.getOwnPropertyDescriptor(sample,s),undefined);}" ++ gate ++ ");"

def control := fixture "false" ",null,null,['resizable']"

theorem locked : probe .closed control = true := by kernel_rfl
theorem swapped : probe .ordinary control = false := by kernel_rfl
theorem rejected : probe .closed
    (fixture "true" ",null,null,['resizable']") = false := by kernel_rfl
theorem missingGate : probe .closed
    (fixture "false" "") = false := by kernel_rfl
theorem ordinaryUpdate : verify .ordinary ⟨.big,.redefine⟩ = true := by kernel_rfl
theorem symbolKeys : verify .ordinary ⟨.big,.symbols⟩ = true := by kernel_rfl
theorem ordinaryData : verify .ordinary ⟨.numeric,.basic⟩ = true := by kernel_rfl
theorem lockedData : verify .closed ⟨.big,.absent⟩ = true := by kernel_rfl
theorem blockFresh : run ⟨.absent,.big,key "foo"⟩ (start .big .absent)
    [.close,.define .foo .data true] = none := by kernel_rfl
theorem removed : run ⟨.symbols,.numeric,key "foo"⟩ (start .numeric .symbols)
    [.define .first .configurable true,.check .first (.configurable true),.value .first] =
    none := by kernel_rfl
theorem counted : verify .numeric ⟨.numeric,.namedData⟩ = true := by kernel_rfl
theorem bigKeys : verify .numeric ⟨.big,.namedData⟩ = true := by kernel_rfl
theorem noNumeric : verify .numeric ⟨.big,.namedMethods⟩ = false := by kernel_rfl

#print axioms JsProof.Test262.TypedDefine.locked
#print axioms JsProof.Test262.TypedDefine.swapped
#print axioms JsProof.Test262.TypedDefine.rejected
#print axioms JsProof.Test262.TypedDefine.missingGate
#print axioms JsProof.Test262.TypedDefine.ordinaryUpdate
#print axioms JsProof.Test262.TypedDefine.symbolKeys
#print axioms JsProof.Test262.TypedDefine.ordinaryData
#print axioms JsProof.Test262.TypedDefine.lockedData
#print axioms JsProof.Test262.TypedDefine.blockFresh
#print axioms JsProof.Test262.TypedDefine.removed
#print axioms JsProof.Test262.TypedDefine.counted
#print axioms JsProof.Test262.TypedDefine.bigKeys
#print axioms JsProof.Test262.TypedDefine.noNumeric
end JsProof.Test262.TypedDefine
