import JModelUint8DecodeEntry

/-!
Read a UTF-16 unit at each step. Capacity is tested before a digit
is inspected. A partial quantum is handled by the selected tail mode.
A completed block is retained even if the suffix later fails.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Uint8DecodeScan
open Test262 Objects Objects.Uint8Text Test262.Uint8Store
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open Values (Text)
open Base64 (Tail Pending advance halt finish)
variable {S : Type} {s t : S} {url : Bool} {mode : Tail}
  {cap : Nat} {text : Text} {d : Decoded}

def scan (url : Bool) (mode : Tail) (cap seen : Nat) (p : Pending) : Text → Code S Decoded
  | [] => if cap = 0 then .done (halt false) else .done (finish mode seen p)
  | u::rest => if cap = 0 then .done (halt false)
    else .read fun _ =>
      match advance url cap p u with
      | .stop bad => .done (halt bad)
      | .next q => scan url mode cap (seen+1) q rest
      | .emit x y z => (scan url mode (cap-3) 0 .start rest).bind fun tail =>
        .done (Base64.commit (seen+1) x y z tail)

theorem scan_eq (cap seen : Nat) (p : Pending) (text : Text) :
    effect (scan url mode cap seen p text) s = some (Base64.scan url mode cap seen p text,s) := by
  induction text generalizing cap seen p with
  | nil =>
    rw [scan,Base64.scan]
    by_cases h : cap = 0
    · rw [ite_eq_left h,ite_eq_left h]; rfl
    · rw [ite_eq_right h,ite_eq_right h]; rfl
  | cons u rest ih =>
    rw [scan,Base64.scan]
    by_cases h : cap = 0
    · rw [ite_eq_left h,ite_eq_left h]; rfl
    rw [ite_eq_right h,ite_eq_right h,effect]
    cases advance url cap p u with
    | stop => rfl
    | next q => exact ih _ _ q
    | emit x y z => rw [Flow.Linear.sequence,ih]; rfl

def decode (url : Bool) (mode : Tail) (text : Text) (cap : Nat) : Code S Decoded :=
  scan url mode cap 0 .start text

theorem decode_iff : Ends (decode url mode text cap) s d t ↔
    Base64.Decodes url mode text cap d ∧ s = t := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,decode,scan_eq,Option.some.injEq,
    Prod.mk.injEq,← Base64.decode_iff]; rfl

theorem bounded (ok : Ends (decode url mode text cap) s d t) :
    Bounded text.length cap d :=
  (decode_iff.mp ok).1.bounds

end JsProof.JSCert.Registered.Uint8DecodeScan
