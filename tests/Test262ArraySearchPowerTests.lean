import Test262ArraySearchPower
import Test262Reflexivity

/-! Synthetic sources. Ordinary parsing has no power rule. An engine
returning a different binary64 value cannot satisfy the extra premise. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SearchScripts.Power.Controls
open Values Objects

def verdict (source : String) : Option Bool := do
  let .ok ts := lexAll source | none
  let ss ← Power.parse ts
  guard (!ss.isEmpty)
  return check ss

def independent (source : String) : Option Bool := do
  let .ok ts := lexAll source | none
  return (SearchScripts.parse ts).isSome

def requests (source : String) : Option (List Offset) := do
  let .ok ts := lexAll source | none
  return calls (transformed ts)

def keyExample := "var arr=[]; arr[Math.pow(2,32)-4]=true; assert.sameValue(arr.lastIndexOf(true),Math.pow(2,32)-4);"
def lengthExample := "var obj={length: 6-Math.pow(2,32)}; assert.sameValue(Array.prototype.indexOf.call(obj, 3),-1);"

theorem key : verdict keyExample = some true := by kernel_rfl
theorem both : requests keyExample = some [.index 4,.expected 4] := by kernel_rfl
theorem length : verdict lengthExample = some true := by kernel_rfl
theorem negative : requests lengthExample = some [.length 6] := by kernel_rfl
theorem ordinary : requests "assert.sameValue([1].indexOf(1),0);" = some [] := by kernel_rfl
theorem literal : requests "assert.sameValue(['Math.pow(2,32)'].indexOf(1),-1);" = some [] := by kernel_rfl
theorem unguarded : independent keyExample = some false := by kernel_rfl
theorem otherExponent : verdict "var a=[]; a[Math.pow(2,33)-2]=1; assert.sameValue(a.indexOf(1),1);" =
    none := by kernel_rfl
theorem changed : verdict "var a=[]; a[Math.pow(2,32)-7]=1; assert.sameValue(a.indexOf(1),Math.pow(2,32)-6);" =
    some false := by kernel_rfl
theorem zeroIsNotNegative : (Offset.length (2^32)).checked = false := by kernel_rfl
theorem refused : ¬ Compound.Power.ExactAt (fun _ _ => .ofNat 0) 2 32 := by
  unfold Compound.Power.ExactAt
  decide

end JsProof.Test262.SearchScripts.Power.Controls

#print axioms JsProof.Test262.SearchScripts.Power.pass
#print axioms JsProof.Test262.SearchScripts.Power.reduced
#print axioms JsProof.Test262.SearchScripts.Power.Controls.key
#print axioms JsProof.Test262.SearchScripts.Power.Controls.both
#print axioms JsProof.Test262.SearchScripts.Power.Controls.length
#print axioms JsProof.Test262.SearchScripts.Power.Controls.negative
#print axioms JsProof.Test262.SearchScripts.Power.Controls.ordinary
#print axioms JsProof.Test262.SearchScripts.Power.Controls.literal
#print axioms JsProof.Test262.SearchScripts.Power.Controls.unguarded
#print axioms JsProof.Test262.SearchScripts.Power.Controls.otherExponent
#print axioms JsProof.Test262.SearchScripts.Power.Controls.changed
#print axioms JsProof.Test262.SearchScripts.Power.Controls.zeroIsNotNegative
#print axioms JsProof.Test262.SearchScripts.Power.Controls.refused
