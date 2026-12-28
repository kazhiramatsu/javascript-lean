import ObjectRegExpIdentifierDecode

/-! A decoded name is non-empty and has the required start and
continuation properties in the pinned Unicode data. Its StringValue
is the exact concatenation of the decoded code points. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpIdentifier
open Test262.Unicode (start follow units)
open Values (Text)

def valid : List Nat → Bool
  | [] => false
  | c :: cs => start c && cs.all follow

inductive Admissible : List Nat → Prop where
  | named : start c = true → (∀ d ∈ cs, follow d = true) → Admissible (c :: cs)

theorem valid_iff : valid ps = true ↔ Admissible ps := by
  cases ps with
  | nil => constructor <;> intro h <;> cases h
  | cons c cs =>
    rw [valid,Bool.and_eq_true_iff]
    constructor
    · rintro ⟨head,tail⟩
      refine .named head ?_
      intro d mem
      induction mem with
      | head => exact (Bool.and_eq_true_iff.mp tail).1
      | tail _ _ ih => exact ih (Bool.and_eq_true_iff.mp tail).2
    · rintro ⟨head,tail⟩
      refine ⟨head,?_⟩
      induction cs with
      | nil => rfl
      | cons d ds ih =>
        rw [List.all_cons,Bool.and_eq_true_iff]
        exact ⟨tail d (.head ds),ih (fun x mem => tail x (.tail d mem))⟩

def decode (regexp : Bool) (s : Text) : Option Text := do
  let ps ← points regexp s.length s
  guard (valid ps)
  return units ps

def Denotes (regexp : Bool) (s key : Text) :=
  ∃ ps, Spells regexp s.length s ps ∧ Admissible ps ∧ key = units ps

theorem decode_iff : decode mode s = some key ↔ Denotes mode s key := by
  constructor
  · unfold decode
    cases eq : points mode s.length s with
    | none => intro h;cases h
    | some ps =>
      dsimp only [Bind.bind,Option.bind]
      cases yes : valid ps with
      | false => intro h;cases h
      | true => intro h;cases h;exact ⟨ps,points_iff.mp eq,valid_iff.mp yes,rfl⟩
  · rintro ⟨ps,spelling,good,rfl⟩
    unfold decode
    rw [points_iff.mpr spelling]
    dsimp only [Bind.bind,Option.bind]
    rw [valid_iff.mpr good]
    rfl

theorem same (a : Denotes left s x) (b : Denotes right t y)
    (p : Spells left s.length s ps) (q : Spells right t.length t ps) : x = y := by
  obtain ⟨_,first,_,rfl⟩ := a
  obtain ⟨_,second,_,rfl⟩ := b
  rw [first.unique p,second.unique q]

end JsProof.Objects.RegExpIdentifier
