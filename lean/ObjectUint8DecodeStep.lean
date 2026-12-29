import ObjectUint8Encode

/-!
ECMA-262 2026 §23.3.3.4–7. One transition per source code unit. Whitespace, padding, digit validation and capacity gates occur in that order. The code never strips an untrusted suffix before deciding the actual read count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4136

namespace JsProof.Objects.Uint8Text.Base64
open JsProof.Values

inductive Tail where
  | loose | strict | stop
  deriving Repr, DecidableEq, Lean.ToExpr

/-- Waiting for the first two or three digits, a second '=' after a
pair, or whitespace/EOF after a complete padded final quantum. -/
inductive Pending where
  | start
  | one (a : Nat)
  | two (a b : Nat)
  | three (a b c : Nat)
  | needPad (a b : Nat)
  | padded2 (a b : Nat)
  | padded3 (a b c : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Step where
  | next (p : Pending)
  | emit (x y z : Nat)
  | stop (syntaxError : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

def space (u : Nat) := decide (u = 9 ∨ u = 10 ∨ u = 12 ∨ u = 13 ∨ u = 32)

def padding : Pending → Step
  | .two a b => .next (.needPad a b)
  | .needPad a b => .next (.padded2 a b)
  | .three a b c => .next (.padded3 a b c)
  | _ => .stop true

def accept (cap : Nat) (n : Nat) : Pending → Step
  | .start => .next (.one n)
  | .one a => .next (.two a n)
  | .two a b => if cap = 1 then .stop false else .next (.three a b n)
  | .three a b c => if cap = 2 then .stop false else .emit (high a b) (middle b c) (low c n)
  | _ => .stop true

def advance (url : Bool) (cap : Nat) (p : Pending) (u : Nat) :=
  if space u then .next p
  else if u = 61 then padding p
  else match digit url u with
    | none => .stop true
    | some n => accept cap n p

def halt (bad : Bool) := Decoded.mk 0 [] bad

def finish (mode : Tail) (seen : Nat) : Pending → Decoded
  | .start => ⟨seen,[],false⟩
  | .one _ | .needPad .. => halt (mode != .stop)
  | .two a b => if mode = .loose then ⟨seen,[high a b],false⟩ else halt (mode != .stop)
  | .three a b c =>
    if mode = .loose then ⟨seen,[high a b,middle b c],false⟩ else halt (mode != .stop)
  | .padded2 a b =>
    if mode = .strict ∧ b % 16 ≠ 0 then halt true else ⟨seen,[high a b],false⟩
  | .padded3 a b c =>
    if mode = .strict ∧ c % 4 ≠ 0 then halt true else ⟨seen,[high a b,middle b c],false⟩

def commit (seen x y z : Nat) (r : Decoded) :=
  Decoded.mk (seen + r.read) (x::y::z::r.bytes) r.syntaxError

/-- 'seen' counts consumed UTF-16 units after the last complete quantum.
A failed or discarded partial suffix contributes nothing to the read count. -/
def scan (url : Bool) (mode : Tail) (cap seen : Nat) (p : Pending) : Text → Decoded
  | [] => if cap = 0 then halt false else finish mode seen p
  | u::us =>
    if cap = 0 then halt false
    else match advance url cap p u with
      | .stop bad => halt bad
      | .next q => scan url mode cap (seen+1) q us
      | .emit x y z => commit (seen+1) x y z (scan url mode (cap-3) 0 .start us)

def decode (url : Bool) (mode : Tail) (s : Text) (cap : Nat) :=
  scan url mode cap 0 .start s

theorem no_capacity (url mode s) : decode url mode s 0 = halt false := by
  cases s <;> rfl

theorem stop_invalid_digit (url cap p) (reject : digit url u = none)
    (notSpace : space u = false) (ordinary : u ≠ 61) :
    advance url cap p u = .stop true := by
  rw [advance,notSpace,ite_eq_right (by decide : ¬false = true),ite_eq_right ordinary,reject]

theorem limit_two (n a b : Nat) : accept 1 n (.two a b) = .stop false := rfl
theorem limit_three (n a b c : Nat) : accept 2 n (.three a b c) = .stop false := rfl

end JsProof.Objects.Uint8Text.Base64
