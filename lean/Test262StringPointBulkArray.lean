import Test262StringPointBulkRealm
import ObjectArrayForInDense
import ObjectArraySetLengthLaws

/-! A fresh, packed array has no inherited numeric indices or setters.
Project its prototype away during element writes, after resolving push.
The final Set of length still runs and preserves the updated object. -/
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
open Arrays (maxLength lengthOf lengthDesc)
open Arrays.DenseForIn (Dense empty extend)
open Arrays.SetLength (Applied)

def numeric (n : Nat) := Objects.Value.primitive (.number (.ofNat n))
def assignment (n : Nat) : Objects.Properties.Fields := {value := some (numeric n)}

structure Full (v : Objects.Value) (o : Object) (n : Nat) : Prop where
  dense : Dense (· = v) o n
  length : o.own lengthKey = some (lengthDesc n true)

theorem start (v : Objects.Value) : Full v empty 0 := ⟨Arrays.DenseForIn.fresh _,rfl⟩

theorem Full.add {n : Nat} (ok : Full v o n) (small : n < maxLength) :
    Full v (extend o n v) (n+1) :=
  ⟨ok.dense.extend_one small rfl, Object.own_put _ _ _⟩

theorem unchanged {o : Object} (own : o.own lengthKey = some (lengthDesc n true)) :
    Arrays.changeSize o n true (assignment n) n = (true,o) := by
  rw [Arrays.changeSize,ite_eq_left (Nat.le_refl _),Arrays.ordinary,Properties.define,own]
  change (match some (Properties.install o lengthKey (lengthDesc n true)) with
    | none => (false,o) | some t => (true,t)) = _
  rw [Properties.install,ite_eq_left own]

theorem Full.written {h : World} (ok : Full v o n) (small : n ≤ maxLength)
    (node : h.node i = some o) (rangeProto : ObjectId) :
    Applied StringCalls.ops rangeProto i (assignment n) h (.normal true,h) := by
  have c : Arrays.SetLength.Converted StringCalls.ops (numeric n) h (.normal (.ofNat n),h) :=
    Strings.coerce_iff.mp rfl
  refine (Arrays.SetLength.normal_iff (v := numeric n) rfl).mpr
    ⟨_,_,_,_,o,n,true,o,c,c,Arrays.SetLength.same_small small,node,ok.dense.size,?_,
      (Arrays.SetLength.restore node).symm⟩
  rw [RegExpSplit.small_uint small]
  exact unchanged ok.length

theorem Full.index {v : Objects.Value} (ok : Full v o n) (small : k < n) :
    o.own (indexKey k) = some (.fresh v) := by
  obtain ⟨x,own⟩ := ok.dense.filled k small
  obtain ⟨_,_,_,_,eq,good⟩ := ok.dense.safe _ _ own rfl
  rw [own,eq,good]

end JsProof.Test262.StringPointBulk
