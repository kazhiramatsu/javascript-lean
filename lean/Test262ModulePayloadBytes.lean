import ObjectImmutableBuffer
import Test262NumericText

/-!
Binary module fixtures cross the string-only Module graph interface as
pairs of lowercase hexadecimal digits. This codec never decodes a code
point from the fixture. The host checks the original byte digest and
the inverse conversion, including for an empty fixture.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ModulePayload.Hex

def nibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat-48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat-87)
  else none

private def pack : Option Nat → Option Nat → Option (List UInt8) → Option (List UInt8)
  | some hi, some lo, some xs =>
    let n := 16 * hi + lo
    if n < 256 then some (UInt8.ofNat n :: xs) else none
  | _,_,_ => none

def read : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | a :: b :: cs => pack (nibble a) (nibble b) (read cs)

inductive Encodes : List Char → List UInt8 → Prop where
  | nil : Encodes [] []
  | pair : nibble a = some hi → nibble b = some lo →
      16 * hi + lo < 256 → Encodes cs xs →
      Encodes (a :: b :: cs) (UInt8.ofNat (16 * hi + lo) :: xs)

theorem decoded {cs xs} (ok : read cs = some xs) : Encodes cs xs := by
  induction cs using read.induct generalizing xs with
  | case1 => cases ok; exact .nil
  | case2 => cases ok
  | case3 a b cs ih =>
    rw [read] at ok
    cases one : nibble a with
    | none => rw [one] at ok; cases ok
    | some hi =>
      rw [one] at ok
      cases two : nibble b with
      | none => rw [two] at ok; cases ok
      | some lo =>
        rw [two] at ok
        cases tail : read cs with
        | none => rw [tail] at ok; cases ok
        | some ys =>
          rw [tail,pack] at ok
          by_cases small : 16 * hi + lo < 256
          · rw [ite_eq_left small] at ok
            cases ok
            exact .pair one two small (ih tail)
          · rw [ite_eq_right small] at ok; contradiction

theorem Encodes.read_eq {cs xs} (h : Encodes cs xs) : read cs = some xs := by
  induction h with
  | nil => rfl
  | pair a b lt _ tail => rw [read,a,b,tail,pack,ite_eq_left lt]

theorem Encodes.unique {cs xs ys} (x : Encodes cs xs) (y : Encodes cs ys) : xs = ys :=
  Option.some.inj (x.read_eq.symm.trans y.read_eq)

theorem Encodes.size {cs xs} (h : Encodes cs xs) : cs.length = 2 * xs.length := by
  induction h with
  | nil => rfl
  | pair _ _ _ _ ih => simp only [List.length_cons,ih,Nat.mul_succ]

theorem Encodes.head {a b cs x xs} (h : Encodes (a::b::cs) (x::xs)) :
    ∃ hi lo, nibble a = some hi ∧ nibble b = some lo ∧ x.toNat = 16 * hi + lo := by
  cases h with
  | pair a b lt _ => exact ⟨_,_,a,b, (UInt8.toNat_ofNat ..).trans (Nat.mod_eq_of_lt lt)⟩

end JsProof.Test262.ModulePayload.Hex
