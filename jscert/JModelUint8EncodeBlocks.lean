import JModelUint8Gate
import Test262Uint8Encode

/-!
Emit the four digits of each full three-byte block before recursing.
The two short endings set the unused bits to zero and honor padding.
Recovery of the input bytes is proved for all admitted octet lists.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8EncodeBlocks
open Test262 Objects Objects.Uint8Text Test262.Uint8Encode
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Values (Text)
open Base64 (pad letter first second third fourth)
variable {S : Type} {s t : S} {xs : List Nat} {a omitPad : Bool} {result : Text}

def quad (a : Bool) (x y z : Nat) : Text :=
  [letter a (first x),letter a (second x y),letter a (third y z),letter a (fourth z)]

def emit (a omitPad : Bool) : List Nat → Code S Text
  | [] => .done []
  | [x] => .done (letter a (first x) :: letter a (second x 0) :: pad omitPad 2)
  | [x,y] => .done (letter a (first x) :: letter a (second x y) ::
      letter a (third y 0) :: pad omitPad 1)
  | x::y::z::rest =>
    (.done (quad a x y z) : Code S Text).bind fun head =>
      (emit a omitPad rest).bind fun tail => .done (head ++ tail)

theorem emit_eq (xs : List Nat) :
    effect (emit a omitPad xs) s = some (Base64.encode a omitPad xs,s) := by
  match xs with
  | [] | [_] | [_,_] => rfl
  | x::y::z::rest =>
    rw [emit,Flow.Linear.sequence,Base64.encode]
    change effect ((emit a omitPad rest).bind fun tail => .done (quad a x y z ++ tail)) s = _
    rw [Flow.Linear.sequence,emit_eq rest]; rfl

theorem exact_iff (legal : Octets xs) :
    Ends (emit a omitPad xs) s result t ↔ Base64.Encodes a omitPad xs result ∧ s = t := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,emit_eq,Option.some.injEq,Prod.mk.injEq,
    Base64.encode_iff legal]

end JsProof.JSCert.Registered.Uint8EncodeBlocks
