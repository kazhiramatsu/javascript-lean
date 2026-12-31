import Test262IntlSpeedSpacing

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSpeedSpacing.Tests
open Values Objects.Intl.Speed Objects.Intl.SpeedSpacing

def partsSource (l k : Place) : Program :=
  .parts l (inputs.map fun x => (x,x.numeral l.locale)) (built fun w => required k w)

def textSource (l : Place) (fake : Bool) : Program :=
  .string l (inputs.map fun x => (x,built fun w => stamped l w (if fake then .zero else x)))

def stringToken (s : String) (l w x) := match lexAll s with
  | .ok [⟨.word t,_⟩] => decide (t = stamped l w x)
  | _ => false

def labelToken (s : String) := match lexAll s with
  | .ok ts => (result .long ts).any fun (v : Names × Tokens) => decide (v.1 = required .japan .long) && v.2.isEmpty
  | _ => false

example : verify true (partsSource .japan .japan) = true := by kernel_rfl
example : verify true (partsSource .taiwan .japan) = false := by kernel_rfl
example : verify false (textSource .taiwan false) = true := by kernel_rfl
example : verify false (textSource .japan true) = false := by kernel_rfl
example : extract (probe .japan .narrow ⟨[6],[160]⟩) = some ⟨[],[160]⟩ := by kernel_rfl
example : extract (probe .taiwan .long ⟨[8201,32],[160]⟩) = some ⟨[8201,32],[160]⟩ := by kernel_rfl
example : stringToken "`時速${longSep.prefix}1${longSep.suffix}キロメートル`" .japan .long .probe =
    true := by kernel_rfl
example : stringToken "`每小時${shortSep.prefix}1${longSep.suffix}公里`" .taiwan .long .probe =
    false := by kernel_rfl
example : labelToken "'long':addUnitParts(numberParts,longSep,'時速','キロメートル')," = true := by kernel_rfl
example : labelToken "'long':addUnitParts(numberParts,shortSep,'時速','キロメートル')," = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.SpeedSpacing.probed
#print axioms JsProof.Objects.Intl.SpeedSpacing.expand
#print axioms JsProof.Test262.IntlSpeedSpacing.passBoth
end JsProof.Test262.IntlSpeedSpacing.Tests
