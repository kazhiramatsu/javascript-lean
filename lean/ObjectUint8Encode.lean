import ObjectUint8Quantum

/-!
RFC 4648 §§4–5. The inverse relation recovers the supplied bytes from the output digits. Zero pad bits are required with and without the equality signs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4126

namespace JsProof.Objects.Uint8Text.Base64
open JsProof.Values

def pad (omitPad : Bool) (n : Nat) : Text :=
  if omitPad then [] else List.replicate n 61

def encode (url omitPad : Bool) : List Nat → Text
  | [] => []
  | [x] => letter url (first x) :: letter url (second x 0) :: pad omitPad 2
  | [x,y] => letter url (first x) :: letter url (second x y) ::
      letter url (third y 0) :: pad omitPad 1
  | x::y::z::xs => letter url (first x) :: letter url (second x y) ::
      letter url (third y z) :: letter url (fourth z) :: encode url omitPad xs

/-- Describe an output independently in terms of its recovered bytes,
with explicit constraints on the two possible shortened tails. -/
inductive Encodes (url omitPad : Bool) : List Nat → Text → Prop where
  | empty : Encodes url omitPad [] []
  | one : digit url i = some a → digit url j = some b → b % 16 = 0 →
      Encodes url omitPad [high a b] (i::j::pad omitPad 2)
  | two : digit url i = some a → digit url j = some b → digit url k = some c →
      c % 4 = 0 →
      Encodes url omitPad [high a b,middle b c] (i::j::k::pad omitPad 1)
  | full : digit url i = some a → digit url j = some b → digit url k = some c →
      digit url l = some d → Encodes url omitPad xs tail →
      Encodes url omitPad (high a b::middle b c::low c d::xs) (i::j::k::l::tail)

variable {url omitPad : Bool} {xs : List Nat} {s : Text}

theorem encoded (ok : Octets xs) : Encodes url omitPad xs (encode url omitPad xs) := by
  induction xs using encode.induct with
  | case1 => exact .empty
  | case2 x =>
    have hu := ok x (.head _)
    have entry := Encodes.one (omitPad := omitPad)
      (inverse url (first_bound hu)) (inverse url (second_bound x (by decide : 0 < 256)))
      (zero_final_two x)
    rw [high_first _ (by decide : 0 < 256)] at entry
    exact entry
  | case3 x y =>
    have hx := ok x (.head _)
    have hy := ok y (.tail _ (.head _))
    have entry := Encodes.two (omitPad := omitPad)
      (inverse url (first_bound hx)) (inverse url (second_bound x hy))
      (inverse url (third_bound y (by decide : 0 < 256))) (zero_final_three y)
    rw [high_first _ hy,mid_second hy (by decide : 0 < 256)] at entry
    exact entry
  | case4 x y z xs ih =>
    have hx := ok x (.head _)
    have hy := ok y (.tail _ (.head _))
    have hz := ok z (.tail _ (.tail _ (.head _)))
    have entry := Encodes.full
      (inverse url (first_bound hx)) (inverse url (second_bound x hy))
      (inverse url (third_bound y hz)) (inverse url (fourth_bound z))
      (ih (fun v mem => ok v (.tail _ (.tail _ (.tail _ mem)))))
    rw [high_first _ hy,mid_second hy hz,low_third hz] at entry
    exact entry

theorem second_final (bound : b < 64) (zero : b % 16 = 0) :
    second (high a b) 0 = b := by
  have eq := second_mid a bound (by decide : 0 < 64)
  rw [middle,zero] at eq
  exact eq

theorem third_final (bound : c < 64) (zero : c % 4 = 0) :
    third (middle b c) 0 = c := by
  have eq := third_low b bound (by decide : 0 < 64)
  rw [low,zero] at eq
  exact eq

theorem Encodes.exact (ok : Encodes url omitPad xs s) : encode url omitPad xs = s := by
  induction ok with
  | empty => rfl
  | one i j zero =>
    obtain ⟨_,rfl⟩ := digit_iff.mp i
    obtain ⟨bound,rfl⟩ := digit_iff.mp j
    rw [encode,first_high _ bound,second_final bound zero]
  | two i j k zero =>
    obtain ⟨_,rfl⟩ := digit_iff.mp i
    obtain ⟨hb,rfl⟩ := digit_iff.mp j
    obtain ⟨hc,rfl⟩ := digit_iff.mp k
    rw [encode,first_high _ hb,second_mid _ hb hc,third_final hc zero]
  | full i j k l _ ih =>
    obtain ⟨_,rfl⟩ := digit_iff.mp i
    obtain ⟨hb,rfl⟩ := digit_iff.mp j
    obtain ⟨hc,rfl⟩ := digit_iff.mp k
    obtain ⟨hd,rfl⟩ := digit_iff.mp l
    rw [encode,first_high _ hb,second_mid _ hb hc,third_low _ hc hd,fourth_low _ hd,ih]

theorem encode_iff (valid : Octets xs) : encode url omitPad xs = s ↔ Encodes url omitPad xs s :=
  ⟨fun eq => eq ▸ encoded valid,Encodes.exact⟩

end JsProof.Objects.Uint8Text.Base64
