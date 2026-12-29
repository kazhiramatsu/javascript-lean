import Test262TypedOtherSetViews

/-!
Fixed argument conversion certificates, independent of any source text.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOtherSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Valid Classified)
open Properties (Fields)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId target firstId secondId)
open TypedColumn (lane ready normalize Normalized Converts Built image)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
set_option Elab.async false

theorem available (e : Element) : Basis e (TypedArrayWrite.isBig e) := by
  apply basis
  cases e <;> decide +kernel

def family (big : Bool) := if big then Family.big else Family.numeric

theorem belongs {e : Element} {big float : Bool}
    (member : e ∈ (family big).elements float) : Basis e big := by
  have yes := (((family big).admitted e float).mp member).1
  have same : big = TypedArrayWrite.isBig e := by
    cases big <;> cases e <;> first | rfl | cases yes
  rw [same]
  exact available e
end JsProof.Test262.TypedOtherSet
