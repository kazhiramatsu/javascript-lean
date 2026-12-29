import Test262UriEncodeRun

/-!
The encoder runs on arbitrary valid UTF-16 unit lists including strings with isolated surrogates. Normal completion has a left inverse under a matching decoder. Failure identifies an unpaired surrogate along the actual CodePointAt traversal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriEncode
open JsProof.Values
open UriCodec (Mode escape preserve octet_escape Pull Decodes prepend)

theorem cons_valid (h : Text.Valid (u::s)) : u < 65536 ∧ Text.Valid s :=
  ⟨Text.valid_singleton.mp ((Text.valid_append (s := [u])).mp h).1,
    ((Text.valid_append (s := [u])).mp h).2⟩

theorem sound (m : Mode) (n : Nat) (bounded : s.length ≤ n) (valid : Text.Valid s) :
    Encodes m s (encode m s) := by
  induction n generalizing s with
  | zero =>
    cases s with
    | nil => exact .done
    | cons => cases bounded
  | succ n ih =>
    cases s with
    | nil => exact .done
    | cons u s =>
      have tail := cons_valid valid
      have enough := Nat.le_of_succ_le_succ bounded
      rw [encode_cons]
      split
      next h => exact one tail.1 h (ih enough tail.2)
      next h =>
        cases s with
        | nil => exact unpaired h no_pair tail.2
        | cons v s =>
          dsimp only
          split
          next pair =>
            exact joined pair (ih (Nat.le_of_succ_le enough) (cons_valid tail.2).2)
          next bad => exact unpaired h (no_pair_iff.mpr bad) tail.2

theorem encode_iff : Text.Valid s ∧ encode m s = r ↔ Encodes m s r := by
  refine ⟨?_,fun ok => ⟨ok.valid,ok.output⟩⟩
  rintro ⟨ok,rfl⟩
  exact sound m s.length (Nat.le_refl _) ok

/-- Fatality is independent of which URI entry point a caller selects.
The relation advances one ordinary unit or consumes a complete pair at a
time. The low half of a pair cannot become a spurious witness. -/
inductive Unpaired : Text → Prop where
  | here (bad : ¬ordinary u) (alone : NoPair u s) : Unpaired (u::s)
  | after (good : ordinary u) (next : Unpaired s) : Unpaired (u::s)
  | afterPair (good : Text.SurrogatePair u v) (next : Unpaired s) : Unpaired (u::v::s)

theorem Unpaired.fails (ok : Unpaired s) (valid : Text.Valid s) (m : Mode) :
    Encodes m s .uriError := by
  induction ok with
  | here bad alone => exact unpaired bad alone (cons_valid valid).2
  | after good _ ih =>
    have h := cons_valid valid
    exact one h.1 good (ih h.2)
  | afterPair good _ ih => exact joined good (ih (cons_valid (cons_valid valid).2).2)

theorem Encodes.failure (ok : Encodes m s r) (error : r = .uriError) : Unpaired s := by
  induction ok with
  | done => cases error
  | unit _ good _ _ ih => exact .after good (ih ((UriCodec.prepend_error _).mp error))
  | pair good _ _ ih => exact .afterPair good (ih ((UriCodec.prepend_error _).mp error))
  | error bad alone _ _ => exact .here bad alone

theorem error_iff (m : Mode) (valid : Text.Valid s) : encode m s = .uriError ↔ Unpaired s :=
  ⟨(sound m _ (Nat.le_refl _) valid).failure,fun bad => (bad.fails valid m).output⟩

theorem single_inverse (small : u < 65536) (good : ordinary u) (next : Decodes m t r) :
    Decodes m (single m u ++ t) (prepend [u] r) := by
  rw [single]
  split
  next hit => exact .unit (plain_ne hit) next
  next miss =>
    have valid : scalar u := ⟨Nat.lt_trans small (by decide),good⟩
    have back := (spelled valid).inverse (Bool.eq_false_iff.mpr miss) next
    rw [Text.encode,ite_eq_left small] at back
    exact back

theorem prepend_inverse (ok : prepend a (.normal b) = .normal t)
    (back : Decodes m (a ++ b) r) : Decodes m t r := by
  cases ok
  exact back

theorem Encodes.inverse (ok : Encodes m s r) (finished : r = .normal t) :
    Decodes m t (.normal s) := by
  induction ok generalizing t with
  | done => cases finished;exact .done
  | @unit u s r small good _ _ ih =>
    cases r with
    | uriError => cases finished
    | normal t =>
      apply prepend_inverse finished
      exact single_inverse small good (ih rfl)
  | @pair u v s r good _ _ ih =>
    cases r with
    | uriError => cases finished
    | normal t =>
      apply prepend_inverse finished
      obtain ⟨valid,escaped⟩ := pair_valid good
      have back := (spelled valid).inverse (escaped m) (ih rfl)
      rw [pair_units good] at back
      exact back
  | error => cases finished

theorem roundtrip (valid : Text.Valid s) (ok : encode m s = .normal t) :
    UriCodec.decode m t = some (.normal s) :=
  UriCodec.decode_iff.mpr ((sound m _ (Nat.le_refl _) valid).inverse ok)

theorem injective (a : Encodes m s (.normal t)) (b : Encodes m s' (.normal t)) : s = s' := by
  have eq := (a.inverse rfl).unique (b.inverse rfl)
  cases eq
  rfl

end JsProof.Test262.UriEncode
