import ValueDomain

/-! ECMA-262 (2025) §§22.2.2.9.3 and 22.2.7.2. A single word escape
without either Unicode flag or ignoreCase matches precisely a basic word
character. The input is a sequence of UTF-16 units. The first admissible
position is characterized independently of the search procedure. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Strings.WordPattern
open Values (Text)

def Basic (u : Nat) :=
  (48 ≤ u ∧ u ≤ 57) ∨ (65 ≤ u ∧ u ≤ 90) ∨ u = 95 ∨ (97 ≤ u ∧ u ≤ 122)

def word (u : Nat) := decide
  ((48 ≤ u ∧ u ≤ 57) ∨ (65 ≤ u ∧ u ≤ 90) ∨ u = 95 ∨ (97 ≤ u ∧ u ≤ 122))

theorem word_iff : word u = true ↔ Basic u := decide_eq_true_iff

inductive At : Text → Nat → Nat → Prop where
  | head : At (u :: xs) 0 u
  | tail : At xs i u → At (v :: xs) (i+1) u

theorem At.unique (one : At s i u) (two : At s i v) : u = v := by
  induction one with
  | head => cases two;rfl
  | tail _ ih => cases two with | tail t => exact ih t

theorem At.bound (ok : At s i u) : i < s.length := by
  induction ok with
  | head => exact Nat.zero_lt_succ _
  | tail _ ih => exact Nat.succ_lt_succ ih

structure Eligible (s : Text) (n i u : Nat) : Prop where
  start : n ≤ i
  atIndex : At s i u
  character : Basic u

structure First (s : Text) (n i u : Nat) : Prop extends Eligible s n i u where
  earliest : ∀ j v, Eligible s n j v → i ≤ j

def Missing (s : Text) (n : Nat) := ∀ i u, ¬ Eligible s n i u

def scan (n : Nat) : Text → Option (Nat × Nat)
  | [] => none
  | u :: xs =>
    if n = 0 ∧ word u = true then some (0,u)
    else (scan (n-1) xs).map (fun p => (p.1+1,p.2))

theorem tail (no : ¬(n = 0 ∧ word x = true)) (yes : Eligible (x :: xs) n i u) :
    ∃ j, i = j+1 ∧ Eligible xs (n-1) j u := by
  obtain ⟨ge,atIndex,character⟩ := yes
  cases atIndex with
  | head => exact False.elim (no ⟨Nat.eq_zero_of_le_zero ge,word_iff.mpr character⟩)
  | @tail _ j _ _ hit => exact ⟨j,rfl,Nat.sub_le_iff_le_add.mpr ge,hit,character⟩

def Correct (s : Text) (n : Nat) : Option (Nat × Nat) → Prop
  | none => Missing s n
  | some (i,u) => First s n i u

theorem correct (s : Text) (n : Nat) : Correct s n (scan n s) := by
  induction s generalizing n with
  | nil => exact fun _ _ ok => by cases ok.atIndex
  | cons x xs ih =>
    rw [scan]
    split
    next yes =>
      exact First.mk ⟨Nat.le_of_eq yes.1,.head,word_iff.mp yes.2⟩ (fun _ _ _ => Nat.zero_le _)
    next no =>
      have prior := ih (n-1)
      cases found : scan (n-1) xs with
      | none =>
        rw [found] at prior
        intro i u hit
        obtain ⟨j,_,ok⟩ := tail no hit
        exact prior j u ok
      | some pair =>
        obtain ⟨i,u⟩ := pair
        rw [found] at prior
        change First xs (n-1) i u at prior
        refine First.mk ⟨Nat.sub_le_iff_le_add.mp prior.start,.tail prior.atIndex,prior.character⟩ ?_
        intro j v candidate
        obtain ⟨k,rfl,ok⟩ := tail no candidate
        exact Nat.succ_le_succ (prior.earliest _ _ ok)

theorem First.unique (a : First s n i u) (b : First s n j v) : i = j ∧ u = v := by
  have eq := Nat.le_antisymm (a.earliest j v b.toEligible) (b.earliest i u a.toEligible)
  cases eq
  exact ⟨rfl,a.atIndex.unique b.atIndex⟩

theorem scan_iff : scan n s = some (i,u) ↔ First s n i u := by
  have ok := correct s n
  constructor
  · intro eq;rw [eq] at ok;exact ok
  · intro found
    cases hit : scan n s with
    | none => rw [hit] at ok;exact False.elim (ok _ _ found.toEligible)
    | some p =>
      obtain ⟨j,v⟩ := p
      rw [hit] at ok
      obtain ⟨rfl,rfl⟩ := found.unique ok
      rfl

theorem missing_iff : scan n s = none ↔ Missing s n := by
  have ok := correct s n
  constructor
  · intro eq;rw [eq] at ok;exact ok
  · intro no
    cases hit : scan n s with
    | none => rfl
    | some p =>
      obtain ⟨j,v⟩ := p
      exact False.elim (no j v (scan_iff.mp hit).toEligible)

end JsProof.Objects.Strings.WordPattern
