import Test262MathNaNLex
import Test262NumericText

/-!
Use the decimal reader and a bounded hexadecimal prefix only at a token boundary. The hexadecimal accumulator is exact for up to eight digits. An identifier suffix always rejects the token.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathScalar
open JsProof.Values
open JsProof.Test262.Runtime (Input)
abbrev Tokens := MathNaN.Tokens

structure Hex where
  value : Nat
  count : Nat
  rest : Input

def consume (a n : Nat) : Input → Hex
  | [] => ⟨a,n,[]⟩
  | c::cs =>
    match NumericText.digit 16 c.toNat with
    | some d => consume (a*16+d) (n+1) cs
    | none => ⟨a,n,c::cs⟩

inductive Digits : Nat → Nat → Input → Hex → Prop
  | empty : Digits a n [] ⟨a,n,[]⟩
  | done : NumericText.digit 16 c.toNat = none → Digits a n (c::cs) ⟨a,n,c::cs⟩
  | next : NumericText.digit 16 c.toNat = some d → d < 16 →
      Digits (a*16+d) (n+1) cs out → Digits a n (c::cs) out

theorem digit_limit (ok : NumericText.digit 16 c = some d) : d < 16 := by
  have lemma' (v : Nat) (test : (if v < 16 then some v else none) = some d) : d < 16 := by
    split at test
    · cases test; assumption
    · cases test
  exact lemma' (if 48 ≤ c ∧ c ≤ 57 then c-48 else if 65 ≤ c ∧ c ≤ 70 then c-55
    else if 97 ≤ c ∧ c ≤ 102 then c-87 else 16) ok

theorem consume_iff : consume a n cs = out ↔ Digits a n cs out := by
  constructor
  · rintro rfl
    induction cs generalizing a n with
    | nil => exact .empty
    | cons c cs ih =>
      rw [consume]
      cases eq : NumericText.digit 16 c.toNat with
      | none => exact .done eq
      | some d => exact .next eq (digit_limit eq) ih
  · intro h
    induction h with
    | empty => rfl
    | done no => rw [consume,no]
    | next ok _ _ ih => rw [consume,ok]; exact ih

theorem Digits.bound (ds : Digits a n cs out) (start : a < 16^n) :
    out.value < 16^out.count := by
  induction ds with
  | empty | done => exact start
  | next _ le _ ih =>
    apply ih
    rw [Nat.pow_succ]
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right 16 (Nat.succ_le_of_lt start))
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left le _

def hex (cs : Input) : Option (Nat × Input) :=
  let h := consume 0 0 cs
  if 0 < h.count ∧ h.count ≤ 8 ∧ h.rest.head?.any idPart = false then some (h.value,h.rest)
  else none

theorem hex_safe (ok : hex cs = some (v,rest)) : v < 2^32 := by
  unfold hex at ok
  dsimp only at ok
  split at ok
  next yes =>
    cases ok
    have range := ((consume_iff (a:=0) (n:=0) (cs:=cs)).mp rfl).bound (by decide)
    exact Nat.lt_of_lt_of_le range (Nat.pow_le_pow_right (by decide : 0 < 16) yes.2.1)
  next => cases ok

def item (line : Bool) (c : Char) (cs : Input) : Option (Option MathNaN.Mark × Bool × Input) := do
  match c, cs with
  | '0','x'::t | '0','X'::t =>
    let (n,r) ← hex t
    return (some (.raw (.number n)),false,r)
  | _,_ => MathNaN.Read.item line c cs

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | f+1,line,c::cs => do
    let (k,next,t) ← item line c cs
    let rest ← scan f next t
    match k with
    | some token => pure (⟨token,line⟩::rest)
    | none => pure rest

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => reject "math-scalar" "unsupported numeric spelling"

end JsProof.Test262.MathScalar
