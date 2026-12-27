import ObjectStringNormalizeOrdering

/-! Unicode 17 §3.11 D115–D116 and R1–R2. The reversed prefix contains
only retained code points. A successful replacement can pass multiple
nonstarters but stops at the first starter. A retained mark of equal or
greater class blocks composition. A consumed mark cannot block it. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Normalization
open Casing (Points Bounded bounded_cons)

def replace (c : Nat) : Points → Option Points
  | [] => none
  | a :: rest =>
    if ccc a = 0 then (pair a c).map fun p => p :: rest
    else if ccc a < ccc c then (replace c rest).map fun out => a :: out
    else none

inductive Joined (c : Nat) : Points → Points → Prop where
  | starter : ccc a = 0 → Composite a c p → Joined c (a :: rest) (p :: rest)
  | pass : ccc b ≠ 0 → ccc b < ccc c → Joined c inside out →
      Joined c (b :: inside) (b :: out)

inductive Clear (c : Nat) : Points → Prop where
  | nil : Clear c []
  | next : ccc b ≠ 0 → ccc b < ccc c → Clear c before → Clear c (b :: before)

def compose (back : Points) : Points → Points
  | [] => back.reverse
  | c :: rest => compose ((replace c back).getD (c :: back)) rest

inductive Composed : Points → Points → Points → Prop where
  | done : Composed back [] back.reverse
  | hit : Joined c back next → Composed next rest result →
      Composed back (c :: rest) result
  | miss : (∀ next, ¬Joined c back next) → Composed (c :: back) rest result →
      Composed back (c :: rest) result

variable {c : Nat} {xs ys back : Points}

theorem Joined.exact (ok : Joined c xs ys) : replace c xs = some ys := by
  induction ok with
  | starter isZero hit => rw [replace,ite_eq_left isZero,pair_iff.mpr hit];rfl
  | pass ne lt _ ih => rw [replace,ite_eq_right ne,ite_eq_left lt,ih];rfl

theorem joined (ok : replace c xs = some ys) : Joined c xs ys := by
  induction xs generalizing ys with
  | nil => cases ok
  | cons a rest ih =>
    rw [replace] at ok
    split at ok
    next isZero =>
      cases found : pair a c with
      | none => rw [found] at ok;cases ok
      | some p => rw [found] at ok;cases ok;exact .starter isZero (pair_iff.mp found)
    next ne =>
      split at ok
      next lt =>
        cases found : replace c rest with
        | none => rw [found] at ok;cases ok
        | some out => rw [found] at ok;cases ok;exact .pass ne lt (ih found)
      next => cases ok

theorem replace_iff : replace c xs = some ys ↔ Joined c xs ys := ⟨joined,Joined.exact⟩

theorem Joined.spans (ok : Joined c xs ys) :
    ∃ marks a p rest, xs = marks ++ a :: rest ∧ ys = marks ++ p :: rest ∧
      Clear c marks ∧ ccc a = 0 ∧ Composite a c p := by
  induction ok with
  | starter isZero hit => exact ⟨[],_,_,_,rfl,rfl,.nil,isZero,hit⟩
  | pass ne lt _ ih =>
    obtain ⟨marks,a,p,rest,rfl,rfl,clear,zero,link⟩ := ih
    exact ⟨_ :: marks,a,p,rest,rfl,rfl,.next ne lt clear,zero,link⟩

theorem Clear.joins (clear : Clear c marks) (zero : ccc a = 0) (link : Composite a c p) :
    Joined c (marks ++ a :: xs) (marks ++ p :: xs) := by
  induction clear with
  | nil => exact .starter zero link
  | next ne lt _ ih => exact .pass ne lt ih

theorem blocked (mark : ccc b ≠ 0) (high : ccc c ≤ ccc b) :
    replace c (b :: xs) = none := by
  rw [replace,ite_eq_right mark,ite_eq_right (Nat.not_lt_of_ge high)]

theorem miss_iff : replace c xs = none ↔ ∀ next, ¬Joined c xs next := by
  constructor
  · intro no out hit
    rw [hit.exact] at no
    cases no
  · intro no
    cases result : replace c xs with
    | none => rfl
    | some out => exact False.elim (no out (joined result))

theorem composed (back xs : Points) : Composed back xs (compose back xs) := by
  induction xs generalizing back with
  | nil => exact .done
  | cons c rest ih =>
    rw [compose]
    cases found : replace c back with
    | some out => exact .hit (joined found) (ih out)
    | none => exact .miss (miss_iff.mp found) (ih (c :: back))

theorem Composed.exact (ok : Composed back xs ys) : compose back xs = ys := by
  induction ok with
  | done => rfl
  | hit yes _ ih => rw [compose,yes.exact];exact ih
  | miss no _ ih => rw [compose,miss_iff.mpr no];exact ih

theorem compose_iff : compose back xs = ys ↔ Composed back xs ys :=
  ⟨fun eq => eq ▸ composed back xs,Composed.exact⟩

theorem Joined.bounded (ok : Joined c xs ys) (valid : Bounded xs) : Bounded ys := by
  induction ok with
  | starter _ hit =>
    rw [bounded_cons] at valid ⊢
    exact ⟨hit.bounded,valid.2⟩
  | pass _ _ _ ih =>
    rw [bounded_cons] at valid ⊢
    exact ⟨valid.1,ih valid.2⟩

theorem Composed.bounded (ok : Composed back xs ys) (old : Bounded back)
    (valid : Bounded xs) : Bounded ys := by
  induction ok with
  | done =>
    intro n mem
    exact old n (List.mem_reverse.mp mem)
  | hit yes _ ih =>
    rw [bounded_cons] at valid
    exact ih (yes.bounded old) valid.2
  | miss _ _ ih =>
    rw [bounded_cons] at valid
    exact ih ((bounded_cons ..).mpr ⟨valid.1,old⟩) valid.2

end JsProof.Objects.Strings.Normalization
