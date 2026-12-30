import Test262Reflexivity
import Test262IntlDigitCoercion

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDigitCoercion.Checks
open Objects Values

open Intl.Digits.Operand
open Intl.Options (ascii)

example : verify ⟨.increment,[⟨.amount 5000,.num 5000⟩,⟨.two,.num 2⟩]⟩ = true :=
  by kernel_rfl
example : verify ⟨.increment,[⟨.byNumber,.num 5⟩,⟨.yes,.num 1⟩]⟩ = true :=
  by kernel_rfl
example : verify ⟨.trailing,[⟨.byText,.str (ascii "stripIfInteger")⟩]⟩ = true :=
  by kernel_rfl
example : verify ⟨.increment,[⟨.amount 3,.num 3⟩]⟩ = false := by kernel_rfl
example : verify ⟨.increment,[⟨.byNumber,.num 2⟩]⟩ = false := by kernel_rfl
example : verify ⟨.trailing,[⟨.byText,.str (ascii "auto")⟩]⟩ = false := by kernel_rfl
example : verify ⟨.trailing,[⟨.missing,.str (ascii "auto")⟩]⟩ = true := by kernel_rfl

def acceptsMethod (body : String) : Bool :=
  match lexAll ("{ valueOf : function ( ) { return " ++ body ++ "; } }") with
  | .ok ts => (Read.operand ts).isSome
  | _ => false
example : acceptsMethod "5" = true := by kernel_rfl
example : acceptsMethod "\n5" = false := by kernel_rfl
example : acceptsMethod "5 * 2" = false := by kernel_rfl

example : (final .trailing .byText).extra.events =
    [.getter "roundingIncrement",.getter "trailingZeroDisplay",.primitive,.inherited,.primitive] := rfl
example : (final .increment .byNumber).extra.events =
    [.getter "notation",.getter "roundingIncrement",.primitive,.primitive] := rfl

#print axioms JsProof.Test262.IntlDigitCoercion.passBoth
end JsProof.Test262.IntlDigitCoercion.Checks
