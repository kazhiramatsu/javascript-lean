import Test262Reflexivity
import Test262IntlSupportedEmpty

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSupportedEmpty.Checks
open Objects Values


example : verify false ⟨.duration,.receivers⟩ = true := by kernel_rfl
example : verify false ⟨.relative,.poison⟩ = true := by kernel_rfl
example : verify false ⟨.segmenter,.counted⟩ = true := by kernel_rfl
example : verify true ⟨.list,.omitted⟩ = true := by kernel_rfl
example : verify false ⟨.list,.omitted⟩ = false := by kernel_rfl
example : verify true ⟨.locale,.omitted⟩ = false := by kernel_rfl
example : verify true ⟨.relative,.poison⟩ = false := by kernel_rfl
example : counter [.undef,.undef] (.ofNat 0) = some (.ofNat 2) := by kernel_rfl

def getter (counted : Bool) (body : String) : Bool :=
  match lexAll ((if counted then "let called; " else "") ++
      "Object.defineProperties(Object.prototype,{'localeMatcher':{get(){" ++ body ++ ";}}});") with
  | .ok ts => (Read.getter counted ts).isSome
  | .error _ => false

example : getter true "++called; return 'best fit'" = true := by kernel_rfl
example : getter true "++called; return\n'best fit'" = false := by kernel_rfl
example : getter true "++called; return 'invalid'" = false := by kernel_rfl
example : getter false "throw new Error('control')" = true := by kernel_rfl
example : getter false "throw\nnew Error('control')" = false := by kernel_rfl

def interpolation (s : String) : Bool :=
  match lexAll s with
  | .ok [⟨.word "#StringOption",_⟩] => true
  | _ => false

example : interpolation "`a${String(options)}b`" = true := by kernel_rfl
example : interpolation "`a${String(x)}b`" = false := by kernel_rfl
example : interpolation "`a${String(options)}b${x}`" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlSupportedEmpty.passBoth
end JsProof.Test262.IntlSupportedEmpty.Checks
