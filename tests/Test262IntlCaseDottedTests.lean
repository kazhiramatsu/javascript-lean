import Test262IntlCaseDotted

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

namespace JsProof.Test262.IntlCaseDotted.Tests
open Objects.Strings.SpecialCase
open Dot

example : acceptable [0x69] = true := by kernel_rfl
example : acceptable [0xd835,0xdc22] = true := by kernel_rfl
example : acceptable [0x49] = false := by kernel_rfl
example : shape [0xd835,0x0307] = false := by kernel_rfl
example : Success [0x12f] .oblique := success (by kernel_rfl) _
example : transform .lithuanian .upper [0x69,0x301,0x307] = [0x49,0x301,0x307] := by kernel_rfl
example : transform .lithuanian .upper [0x69,0x323,0xd800,0xddfd,0x307] =
    [0x49,0x323,0xd800,0xddfd] := by kernel_rfl
example : transform .lithuanian .upper [0x69,0x41,0x307] = [0x49,0x41,0x307] := by kernel_rfl
example : arithmetic 0xd835 0xdc22 = some (.ofNat 0x1d422) := by kernel_rfl

def sample : IntlCase.Trial := ⟨[105],.upper,.lithuanian,[73]⟩
example : verify ⟨sample,sample,[[105]],2⟩ = false := by kernel_rfl
example : verify ⟨sample,sample,[],0⟩ = false := by kernel_rfl
example : verify ⟨sample,sample,[[105]],1⟩ = true := by kernel_rfl

def isStep (id gap : String) : Bool := match lexAll (
    "for(var i=0;i<softDotted.length;++i){assert.sameValue((softDotted[i]+'\\u0307')" ++
    ".toLocaleUpperCase('lt'),softDotted[" ++ id ++ "].toLocaleUpperCase('und')" ++ gap ++
    ",'scalar '+charInfo(softDotted[i])+'!');}") with
  | .ok ts => match iteration [] ts with
    | some [] => true
    | _ => false
  | _ => false

example : isStep "i" "" = true := by kernel_rfl
example : isStep "0" "" = false := by kernel_rfl
example : isStep "i" "+'extra'" = false := by kernel_rfl

def validReturn (s : String) := match lexAll s with
  | .ok ts => (ret ts).isSome
  | _ => false

example : validReturn "return 'U+';" = true := by kernel_rfl
example : validReturn "return\n'U+';" = false := by kernel_rfl
example : validReturn "return/*\r*/'U+';" = false := by kernel_rfl
end JsProof.Test262.IntlCaseDotted.Tests

#print axioms JsProof.Test262.IntlCaseDotted.passBoth
#print axioms JsProof.Test262.IntlCaseDotted.verified
