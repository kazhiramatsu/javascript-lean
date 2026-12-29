import Test262UriEncodeInverse

/-!
ECMA-262 2025 §§11.1.4, 19.2.6.5. A unit in the surrogate range is either consumed together with its matching trailing unit or encounters the first unpaired surrogate. An exception discards the already rendered prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriEncode
open JsProof.Values
open UriCodec (Mode escape preserve octet_escape Pull Decodes prepend)

def ordinary (u : Nat) := u < 0xD800 ∨ 0xE000 ≤ u
instance decidableOrdinary (u : Nat) : Decidable (ordinary u) := by
  unfold ordinary; infer_instance

def single (m : Mode) (u : Nat) := if plain m u then [u] else print u

/-- This function is specified on valid code units. The result is a
mathematical text, before any optional implementation resource check. -/
def encode (m : Mode) : Text → UriCodec.Result
  | [] => .normal []
  | u::s =>
    if ordinary u then prepend (single m u) (encode m s)
    else match s with
      | [] => .uriError
      | v::t =>
        if Text.SurrogatePair u v then prepend (print (Text.pairPoint u v)) (encode m t)
        else .uriError

theorem encode_cons (m : Mode) (u : Nat) (s : Text) : encode m (u::s) =
    if ordinary u then prepend (single m u) (encode m s)
    else match s with
      | [] => .uriError
      | v::t =>
        if Text.SurrogatePair u v then prepend (print (Text.pairPoint u v)) (encode m t)
        else .uriError := by
  rw [encode.eq_def]
  rfl

def NoPair (u : Nat) (s : Text) :=
  ∀ v, Text.unitAt (u::s) 1 = some v → ¬Text.SurrogatePair u v

theorem lone (outside : ordinary u) (s : Text) : NoPair u s := by
  intro v _ pair
  cases outside with
  | inl lt => exact Nat.not_lt_of_ge pair.1 lt
  | inr ge => exact Nat.not_lt_of_ge ge (Nat.lt_trans pair.2.1 (by decide))

theorem no_pair : NoPair u [] := by
  intro _ read;cases read

theorem no_pair_iff : NoPair u (v::s) ↔ ¬Text.SurrogatePair u v := by
  refine ⟨fun h => h v rfl,fun h y read => ?_⟩
  change some v = some y at read
  cases read
  exact h

theorem unit_point (alone : NoPair u s) : Text.codePointAt (u::s) 0 = some u :=
  Text.codePointAt_unit rfl alone

theorem full_point (pair : Text.SurrogatePair u v) :
    Text.codePointAt (u::v::s) 0 = some (Text.pairPoint u v) :=
  Text.codePointAt_pair rfl rfl pair

theorem restricted (notOrdinary : ¬ordinary u) : 0xD800 ≤ u ∧ u < 0xE000 :=
  ⟨Nat.le_of_not_lt (fun h => notOrdinary (.inl h)), Nat.lt_of_not_ge (fun h => notOrdinary (.inr h))⟩

inductive Encodes (m : Mode) : Text → UriCodec.Result → Prop where
  | done : Encodes m [] (.normal [])
  | unit (small : u < 65536) (good : ordinary u)
    (point : Text.codePointAt (u::s) 0 = some u) (next : Encodes m s r) :
      Encodes m (u::s) (prepend (single m u) r)
  | pair (good : Text.SurrogatePair u v)
    (point : Text.codePointAt (u::v::s) 0 = some (Text.pairPoint u v)) (next : Encodes m s r) :
      Encodes m (u::v::s) (prepend (print (Text.pairPoint u v)) r)
  | error (bad : ¬ordinary u) (alone : NoPair u s) (rest : Text.Valid s)
    (point : Text.codePointAt (u::s) 0 = some u) : Encodes m (u::s) .uriError

theorem one (small : u < 65536) (good : ordinary u) (next : Encodes m s r) :
    Encodes m (u::s) (prepend (single m u) r) :=
  .unit small good (unit_point (lone good s)) next

theorem joined (pair : Text.SurrogatePair u v) (next : Encodes m s r) :
    Encodes m (u::v::s) (prepend (print (Text.pairPoint u v)) r) :=
  .pair pair (full_point pair) next

theorem unpaired (bad : ¬ordinary u) (alone : NoPair u s) (rest : Text.Valid s) :
    Encodes m (u::s) .uriError :=
  .error bad alone rest (unit_point alone)

theorem Encodes.output (ok : Encodes m s r) : encode m s = r := by
  induction ok with
  | done => rfl
  | unit _ good _ _ ih => rw [encode_cons,ite_eq_left good,ih]
  | pair good _ _ ih =>
    have no := fun h => no_pair_iff.mp (lone h (_::[])) good
    rw [encode_cons,ite_eq_right no]
    dsimp only
    rw [ite_eq_left good,ih]
  | @error u s bad alone _ _ =>
    rw [encode_cons,ite_eq_right bad]
    cases s with
    | nil => rfl
    | cons v t => exact ite_eq_right (no_pair_iff.mp alone)

theorem Encodes.valid (ok : Encodes m s r) : Text.Valid s := by
  induction ok with
  | done => intro _ h;cases h
  | unit small _ _ _ ih => exact Text.valid_append.mpr ⟨Text.valid_singleton.mpr small,ih⟩
  | pair good _ _ ih =>
    have a := Text.valid_singleton.mpr (Nat.lt_trans good.2.1 (by decide : 0xDC00 < 65536))
    have b := Text.valid_singleton.mpr (Nat.lt_trans good.2.2.2 (by decide : 0xE000 < 65536))
    exact Text.valid_append.mpr ⟨a,Text.valid_append.mpr ⟨b,ih⟩⟩
  | error bad _ rest _ =>
    have hi := Nat.lt_trans (restricted bad).2 (by decide : 0xE000 < 65536)
    exact Text.valid_append.mpr ⟨Text.valid_singleton.mpr hi,rest⟩

theorem Encodes.unique (a : Encodes m s r) (b : Encodes m s t) : r = t :=
  a.output.symm.trans b.output

end JsProof.Test262.UriEncode
