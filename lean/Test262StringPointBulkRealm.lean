import Test262StringCodes
import Test262StringPointApply
import ObjectCompoundPower
import Test262CompoundNumbers

/-! The static method and its descriptor come from the String
intrinsics table. All helper methods are reached through real property
reads, including inherited Function.prototype.apply. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringPointBulk
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open Objects.Compound.Power (Engine Inputs ExactAt)
open Assign (indexKey lengthKey)

def fn := StringCodes.Method.points.id
def method := StringCodes.Method.points.name
def mathId := StringCodes.initial.nodes.length
def powId := mathId+1
def pushId := mathId+2
def applyId := mathId+3
def enumId := mathId+4
def rangeId := mathId+5

def initial : World :=
  let h := StringCodes.initial
  let add (h : World) i name j := h.setNode i (((h.node i).getD {}).put (key name) (BoxedBrand.link j))
  let t := add (add (add h 34 "Math" mathId) 34 "RangeError" rangeId) 1 "push" pushId
  let u := add (add t 0 "propertyIsEnumerable" enumId) 38 "apply" applyId
  let root := (((u.node 34).getD {}).put (key "Infinity")
    (.data (.primitive (.number .posInfinity)) false false false)).put (key "NaN")
    (.data (.primitive (.number .nan)) false false false)
  let g := u.setNode 34 (root.put (key "undefined") (.data .undef false false false))
  let f := GeneratorMeta.fn 38
  {g with nodes := g.nodes ++ [StringScripts.proto 0 [(key "pow",BoxedBrand.link powId)],
    f "pow" 2,f "push" 1,f "apply" 2,f "propertyIsEnumerable" 1,f "RangeError" 1]}

def Names (i : ObjectId) (name : String) (v : Objects.Value) :=
  Get getter initial i (key name) (.object i) 3 (.normal v,initial)

theorem installed : StringCodes.Selected initial .points initial ∧
    Names 34 "Math" (.object mathId) ∧ Names mathId "pow" (.object powId) ∧
    Names fn "apply" (.object applyId) ∧ Names 1 "push" (.object pushId) ∧
    Names 34 "RangeError" (.object rangeId) ∧
    Names 34 "Infinity" (.primitive (.number .posInfinity)) ∧
    Names 34 "NaN" (.primitive (.number .nan)) ∧ Names 34 "undefined" .undef :=
  ⟨StringCodes.selected rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

def observed (i : ObjectId) (k : Key) := decide (i = 35 ∧ k = key method)

theorem metadata :
    Names fn "length" (.primitive (.number (.ofNat 1))) ∧
    Names fn "name" (GeneratorMeta.str method) ∧
    Names 35 "propertyIsEnumerable" (.object enumId) ∧
    OwnCheck.Probe.Checked StringCalls.ops.conversion StringCalls.ops.toPrimitive observed
      .propertyIsEnumerable (.object 35) (GeneratorMeta.str method) initial
      (.normal (.primitive (.flag false)),initial) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,OwnCheck.Probe.run_iff.mp rfl⟩

end JsProof.Test262.StringPointBulk
