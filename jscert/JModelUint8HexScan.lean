import JModelUint8Delivery
import Test262Uint8Hex

/-!
Parity precedes the capacity check. Otherwise process exactly one
pair at a time, retaining each emitted byte even if a later pair fails.
Encoding visits each byte and emits its two lower-case hex digits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8HexScan
open Test262 Objects Objects.Uint8Text Test262.Uint8Store
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Values (Text)
open RegExpEscape (byte readByte)
variable {S : Type} {s t : S} {text : Text} {n : Nat} {r : Decoded}

def scan : Text → Nat → Code S Decoded
  | _,0 => .done Hex.empty
  | [],_+1 => .done Hex.empty
  | [_],_+1 => .done Hex.fail
  | a::b::rest,k+1 =>
    .read fun _ => match readByte a b with
    | none => .done Hex.fail
    | some v => (scan rest k).bind fun tail => .done (Hex.emit v tail)

theorem scan_eq (text : Text) (n : Nat) : effect (scan text n) s = some (Hex.scan text n,s) := by
  induction n generalizing text with
  | zero => rw [scan,Hex.scan]; rfl
  | succ n ih =>
    match text with
    | [] | [_] => rfl
    | a::b::rest =>
      rw [scan,effect,Hex.scan]
      cases readByte a b with
      | none => rfl
      | some v => rw [Flow.Linear.sequence,ih]; rfl

def decode (text : Text) (n : Nat) : Code S Decoded :=
  if text.length % 2 = 0 then scan text n else .done Hex.fail

theorem decode_eq (text : Text) (n : Nat) : effect (decode text n) s = some (Hex.decode text n,s) := by
  rw [decode,Hex.decode]
  by_cases yes : text.length % 2 = 0
  · rw [ite_eq_left yes,ite_eq_left yes,scan_eq]
  · rw [ite_eq_right yes,ite_eq_right yes]; rfl

theorem decoded : Ends (decode text n) s r t ↔ Hex.Decodes text n r ∧ s = t := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,decode_eq,Option.some.injEq,Prod.mk.injEq,
    Hex.decode_iff]

def encode : List Nat → Code S Text
  | [] => .done []
  | b::rest => .read fun _ => (encode rest).bind fun suffix => .done (byte b ++ suffix)

theorem encode_eq (xs : List Nat) : effect (encode xs) s = some (Hex.encode xs,s) := by
  induction xs with
  | nil => rfl
  | cons b bs ih => rw [encode,effect,Flow.Linear.sequence,ih,Hex.encode]; rfl

end JsProof.JSCert.Registered.Uint8HexScan
