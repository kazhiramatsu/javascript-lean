import Test262CompoundNumbers
import Test262UriCodecOctet
import Test262GeneratorMetaSyntax

/-!
decimalToHexString.js. Check each >>>, >> and & against the bit-level Number operations before emitting a hexadecimal digit. An unsupported operation never counts as a failed test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessFacts
open Values (Number Text)
open Compound.ArithmeticNumber (run unsigned)
namespace Hex

def test (x : Number) (wanted : Nat) : Bool :=
  decide (run x (.ofNat 15) .band = some (.ofNat wanted))

theorem tested {x : Number} {n : Nat} {u : Unit} (ok : (guard (test x n) : Option Unit) = some u) :
    run x (.ofNat 15) .band = some (.ofNat n) := by
  unfold test at ok
  exact of_decide_eq_true (GeneratorMeta.guarded ok)

def digits : Nat → Nat → Option Text
  | _,0 => some []
  | 0,_+1 => none
  | fuel+1,n+1 => do
    let x := Number.ofNat (n+1)
    guard (test x ((n+1)%16))
    guard (decide (run x (.ofNat 4) .ushr = some (.ofNat ((n+1)/16))))
    pure ((← digits fuel ((n+1)/16)) ++ [UriCodec.hex ((n+1)%16)])

inductive Written : Nat → Text → Prop where
  | stop : Written 0 []
  | nibble (mask : run (.ofNat (n+1)) (.ofNat 15) .band = some (.ofNat ((n+1)%16)))
      (shift : run (.ofNat (n+1)) (.ofNat 4) .ushr = some (.ofNat ((n+1)/16)))
      (higher : Written ((n+1)/16) before)
      (spelling : NumericText.digit 16 d = some ((n+1)%16)) :
      Written (n+1) (before ++ [d])

theorem written {n z fuel} (ok : digits fuel n = some z) : Written n z := by
  induction fuel generalizing n z with
  | zero =>
    cases n with
    | zero => cases ok;exact .stop
    | succ => cases ok
  | succ _ ih =>
    cases n with
    | zero => cases ok;exact .stop
    | succ n =>
      obtain ⟨_,low,rest⟩ := GeneratorMeta.unpack ok
      obtain ⟨_,high,rest⟩ := GeneratorMeta.unpack rest
      obtain ⟨before,earlier,out⟩ := GeneratorMeta.unpack rest
      cases out
      exact .nibble (tested low) (of_decide_eq_true (GeneratorMeta.guarded high))
        (ih earlier) (UriCodec.hex_iff (Nat.mod_lt _ (by decide)))

def padded (s : Text) := List.replicate (4 - s.length) 48 ++ s
theorem minimum (s : Text) : 4 ≤ (padded s).length := by
  rw [padded,List.length_append,List.length_replicate]
  by_cases h : s.length ≤ 4
  · rw [Nat.sub_add_cancel h];exact Nat.le_refl _
  · exact Nat.le_trans (Nat.le_of_not_ge h) (Nat.le_add_left _ _)

def full (x : Number) : Option Text := do
  guard (decide (run x .posZero .ushr = some (.ofNat (unsigned x))))
  pure (padded (← digits 8 (unsigned x)))

theorem rendered {x s} (ok : full x = some s) :
    run x .posZero .ushr = some (.ofNat (unsigned x)) ∧
    ∃ raw, Written (unsigned x) raw ∧ s = padded raw ∧ 4 ≤ s.length := by
  obtain ⟨_,convert,rest⟩ := GeneratorMeta.unpack ok
  obtain ⟨raw,core,out⟩ := GeneratorMeta.unpack rest
  cases out
  exact ⟨of_decide_eq_true (GeneratorMeta.guarded convert),_,written core,rfl,minimum _⟩

def percent (x : Number) : Option Text := do
  let b := unsigned x % 256
  let high ← run x (.ofNat 4) .shr
  guard (test high (b/16))
  guard (test x (b%16))
  pure (UriCodec.escape b)

theorem percent_byte {x s} (ok : percent x = some s) :
    let b := unsigned x % 256
    ∃ high h l, run x (.ofNat 4) .shr = some high ∧
      run high (.ofNat 15) .band = some (.ofNat (b/16)) ∧
      run x (.ofNat 15) .band = some (.ofNat (b%16)) ∧
      s = [37,h,l] ∧ UriCodec.octet h l = some b := by
  obtain ⟨high,shift,rest⟩ := GeneratorMeta.unpack ok
  obtain ⟨_,msb,rest⟩ := GeneratorMeta.unpack rest
  obtain ⟨_,lsb,out⟩ := GeneratorMeta.unpack rest
  cases out
  exact ⟨high,_,_,shift,tested msb,
    tested lsb,rfl,UriCodec.octet_escape (Nat.mod_lt _ (by decide))⟩

end Hex

end JsProof.Test262.HarnessFacts
