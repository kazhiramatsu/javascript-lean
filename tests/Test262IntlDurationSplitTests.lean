import Test262Reflexivity
import Test262IntlDurationSplit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationSplit.Checks
open Objects Values


open Intl.Duration
open IntlDurationTime (periods)

def arm (divide : Bool) (s : String) :=
  match lexAll s with
  | .error _ => false
  | .ok ts => match Read.arm divide ts .minutes with
    | some [] => true
    | _ => false

def critical (s : String) :=
  match lexAll s with
  | .error _ => false
  | .ok ts => match Read.loop "i" [.number 0] ts with
    | some [] => true
    | _ => false

example : arm true "case 'minutes':return value/(60n*1_000_000_000n);" = true := by kernel_rfl
example : arm true "case 'minutes':return value/60n*1_000_000_000n;" = false := by kernel_rfl
example : arm false "case 'minutes':return value * 60n * 1_000_000_000n;" = true := by kernel_rfl
example : arm false "case 'minutes':return/*a\nb*/value * 60n * 1_000_000_000n;" = false := by kernel_rfl
example : arm false "case 'minutes':return value * 60 * 1_000_000_000n;" = false := by kernel_rfl
example : critical "for(let i=0;i<units.length;++i){" = true := by kernel_rfl
example : critical "for(let i=0;i<=units.length;++i){" = false := by kernel_rfl
example : critical "for(let i=0;i<units.length;+ +i){" = false := by kernel_rfl
example : verify ⟨periods.reverse⟩ = false := by kernel_rfl
example : (flipped 0).bits.toNat = 0 := by kernel_rfl
example : frontier.final.remaining = 0 := by kernel_rfl
example : (frontier.final.parts.record false).normalized = Int.ofNat limit := by kernel_rfl
example : (frontier.final.parts.bump.record true).normalized = -(Int.ofNat ceiling) := by kernel_rfl
example : (frontier.final.parts.record true).valid = true := by kernel_rfl
example : (frontier.final.parts.bump.record false).valid = false := by kernel_rfl
example : prefixCount (schedule periods) = 91 := by kernel_rfl

#print axioms JsProof.Test262.IntlDurationSplit.passBoth
#print axioms JsProof.Test262.IntlDurationSplit.contrast
end JsProof.Test262.IntlDurationSplit.Checks
