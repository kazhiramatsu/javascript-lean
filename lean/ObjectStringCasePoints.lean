import ObjectStringUnicode
import ObjectStringCaseTable

/-! StringToCodePoints and CodePointsToString for casing. An isolated
surrogate is preserved verbatim as a code point. Only an adjacent
leading and trailing surrogate pair consumes two code units. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Casing
open Values (Text)
open Values.Text (SurrogatePair pairPoint)

def decode : Text → Points
  | [] => []
  | [u] => [u]
  | u :: v :: tail =>
    if SurrogatePair u v then pairPoint u v :: decode tail
    else u :: decode (v :: tail)

def units : Points → Text
  | [] => []
  | c :: cs => Text.encode c ++ units cs

inductive Decoded : Text → Points → Prop
  | done : Decoded [] []
  | single : (∀ v ys, xs = v :: ys → ¬SurrogatePair u v) → Decoded xs cs →
      Decoded (u :: xs) (u :: cs)
  | pair : SurrogatePair u v → Decoded xs cs → Decoded (u :: v :: xs) (pairPoint u v :: cs)

variable {xs : Text} {cs : Points} {c : Nat}

theorem decoded (xs : Text) : Decoded xs (decode xs) := by
  induction xs using decode.induct with
  | case1 => exact .done
  | case2 u => exact .single (by intro _ _ no;cases no) .done
  | case3 _ _ _ pair ih =>
    rw [decode,ite_eq_left pair]
    exact .pair pair ih
  | case4 _ _ _ no ih =>
    rw [decode,ite_eq_right no]
    exact .single (by intro _ _ eq;cases eq;exact no) ih

theorem Decoded.exact (ok : Decoded xs cs) : decode xs = cs := by
  induction ok with
  | done => rfl
  | @single rest u _ no _ ih =>
    cases rest with
    | nil => exact congrArg (List.cons u) ih
    | cons => rw [decode,ite_eq_right (no _ _ rfl),ih]
  | pair pair _ ih => rw [decode,ite_eq_left pair,ih]

theorem Decoded.first (ok : Decoded xs (c :: cs)) :
    Text.codePointAt xs 0 = some c := by
  cases ok with
  | single no => exact Unicode.single_point no
  | pair p => exact (Unicode.paired p _).1

theorem Decoded.bounded (ok : Decoded xs cs) (valid : Text.Valid xs) : Bounded cs := by
  induction ok with
  | done => intro _ no;cases no
  | single _ _ ih =>
    rw [Unicode.valid_cons] at valid
    exact (bounded_cons ..).mpr ⟨Nat.lt_trans valid.1 (by decide),ih valid.2⟩
  | pair pair _ ih =>
    rw [Unicode.valid_cons,Unicode.valid_cons] at valid
    exact (bounded_cons ..).mpr ⟨(Text.pairPoint_range pair).2,ih valid.2.2⟩

theorem Decoded.inverse (ok : Decoded xs cs) (valid : Text.Valid xs) : units cs = xs := by
  induction ok with
  | done => rfl
  | single _ _ ih =>
    rw [Unicode.valid_cons] at valid
    rw [units,ih valid.2,Text.encode,ite_eq_left valid.1]
    rfl
  | pair pair _ ih =>
    rw [Unicode.valid_cons,Unicode.valid_cons] at valid
    rw [units,Unicode.encode_pair pair,ih valid.2.2]
    rfl

theorem decoded_roundtrip (valid : Text.Valid xs) : units (decode xs) = xs :=
  (decoded xs).inverse valid

theorem units_valid (ok : Bounded cs) : Text.Valid (units cs) := by
  induction cs with
  | nil => intro _ no;cases no
  | cons _ _ ih =>
    rw [bounded_cons] at ok
    exact Text.valid_append.mpr ⟨Text.encode_valid ok.1,ih ok.2⟩

end JsProof.Objects.Strings.Casing
