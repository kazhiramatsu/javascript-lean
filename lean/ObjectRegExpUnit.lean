import ObjectRegExpWord

/-! ECMA-262 (2025) §§22.2.2.7 and 22.2.7.2. The input is a sequence
of UTF-16 code units, without Unicode mode or case folding. First
derive the least eligible index for any one-unit character test. A
sticky search accepts it only if that index is exactly lastIndex. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpUnit
open Values (Text)
open Strings.WordPattern (At word)

inductive Atom where
  | wordChar | digit | dot (all : Bool) | literal (unit : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

def Atom.accept : Atom → Nat → Bool
  | .wordChar => word
  | .digit => fun u => decide (48 ≤ u ∧ u ≤ 57)
  | .literal c => fun u => decide (u = c)
  | .dot all => fun u => all || decide (u ≠ 10 ∧ u ≠ 13 ∧ u ≠ 8232 ∧ u ≠ 8233)

theorem line_terminators :
    [10,13,8232,8233].map (Atom.accept (.dot false)) = [false,false,false,false] ∧
    [10,13,8232,8233].map (Atom.accept (.dot true)) = [true,true,true,true] := ⟨rfl,rfl⟩

abbrev Test := Nat → Bool

structure Eligible (test : Test) (s : Text) (n i u : Nat) : Prop where
  start : n ≤ i
  atIndex : At s i u
  character : test u = true

structure First (test : Test) (s : Text) (n i u : Nat) : Prop extends Eligible test s n i u where
  earliest : ∀ j v, Eligible test s n j v → i ≤ j

def Missing (test : Test) (s : Text) (n : Nat) := ∀ i u, ¬ Eligible test s n i u

def scan (test : Test) (n : Nat) : Text → Option (Nat × Nat)
  | [] => none
  | u :: xs =>
    if n = 0 ∧ test u = true then some (0,u)
    else (scan test (n-1) xs).map (fun p => (p.1+1,p.2))

theorem word_agrees (n : Nat) (s : Text) :
    scan Atom.wordChar.accept n s = Strings.WordPattern.scan n s := by
  induction s generalizing n with
  | nil => rfl
  | cons x xs ih => rw [scan,Strings.WordPattern.scan,ih];rfl

variable {test : Test}

theorem tail (no : ¬(n = 0 ∧ test x = true)) (yes : Eligible test (x :: xs) n i u) :
    ∃ j, i = j+1 ∧ Eligible test xs (n-1) j u := by
  obtain ⟨ge,atIndex,character⟩ := yes
  cases atIndex with
  | head => exact False.elim (no ⟨Nat.eq_zero_of_le_zero ge,character⟩)
  | @tail _ j _ _ hit => exact ⟨j,rfl,Nat.sub_le_iff_le_add.mpr ge,hit,character⟩

def Correct (test : Test) (s : Text) (n : Nat) : Option (Nat × Nat) → Prop
  | none => Missing test s n
  | some (i,u) => First test s n i u

theorem correct (test : Test) (s : Text) (n : Nat) : Correct test s n (scan test n s) := by
  induction s generalizing n with
  | nil => exact fun _ _ ok => by cases ok.atIndex
  | cons x xs ih =>
    rw [scan]
    split
    next yes =>
      exact First.mk ⟨Nat.le_of_eq yes.1,.head,yes.2⟩ (fun _ _ _ => Nat.zero_le _)
    next no =>
      have prior := ih (n-1)
      cases found : scan test (n-1) xs with
      | none =>
        rw [found] at prior
        intro i u hit
        obtain ⟨j,_,ok⟩ := tail no hit
        exact prior j u ok
      | some pair =>
        obtain ⟨i,u⟩ := pair
        rw [found] at prior
        change First test xs (n-1) i u at prior
        refine First.mk ⟨Nat.sub_le_iff_le_add.mp prior.start,.tail prior.atIndex,prior.character⟩ ?_
        intro j v candidate
        obtain ⟨k,rfl,ok⟩ := tail no candidate
        exact Nat.succ_le_succ (prior.earliest _ _ ok)

theorem First.unique (a : First test s n i u) (b : First test s n j v) : i = j ∧ u = v := by
  have eq := Nat.le_antisymm (a.earliest j v b.toEligible) (b.earliest i u a.toEligible)
  cases eq
  exact ⟨rfl,a.atIndex.unique b.atIndex⟩

theorem scan_iff : scan test n s = some (i,u) ↔ First test s n i u := by
  have ok := correct test s n
  constructor
  · intro eq;rw [eq] at ok;exact ok
  · intro found
    cases hit : scan test n s with
    | none => rw [hit] at ok;exact False.elim (ok _ _ found.toEligible)
    | some p =>
      obtain ⟨j,v⟩ := p
      rw [hit] at ok
      obtain ⟨rfl,rfl⟩ := found.unique ok
      rfl

def search (test : Test) (sticky : Bool) (n : Nat) (s : Text) :=
  (scan test n s).bind fun hit =>
    if sticky && decide (hit.1 ≠ n) then none else some hit

def Hit (test : Test) (sticky : Bool) (s : Text) (n i u : Nat) :=
  First test s n i u ∧ (sticky = true → i = n)

theorem hit_iff : search test sticky n s = some (i,u) ↔ Hit test sticky s n i u := by
  constructor
  · intro ok
    unfold search at ok
    cases found : scan test n s with
    | none => rw [found] at ok;cases ok
    | some pair =>
      obtain ⟨j,v⟩ := pair
      rw [found] at ok
      dsimp only [Option.bind] at ok
      split at ok
      next => cases ok
      next no =>
        cases ok
        refine ⟨scan_iff.mp found,fun yes => ?_⟩
        by_cases same : i = n
        · exact same
        · exact False.elim (no (Bool.and_eq_true_iff.mpr ⟨yes,decide_eq_true same⟩))
  · rintro ⟨first,exactIndex⟩
    rw [search,scan_iff.mpr first]
    dsimp only [Option.bind]
    split
    next yes =>
      obtain ⟨flag,bad⟩ := Bool.and_eq_true_iff.mp yes
      exact False.elim (of_decide_eq_true bad (exactIndex flag))
    next => rfl

theorem miss_iff :
    search test sticky n s = none ↔ ∀ i u, ¬ Hit test sticky s n i u := by
  constructor
  · intro absent i u hit;cases absent.symm.trans (hit_iff.mpr hit)
  · intro no
    cases found : search test sticky n s with
    | none => rfl
    | some p => cases p;exact False.elim (no _ _ (hit_iff.mp found))

theorem sticky_iff :
    search test true n s = some (i,u) ↔ i = n ∧ At s n u ∧ test u = true := by
  rw [hit_iff]
  constructor
  · rintro ⟨first,atStart⟩
    cases atStart rfl
    exact ⟨rfl,first.atIndex,first.character⟩
  · rintro ⟨rfl,atStart,matched⟩
    exact ⟨⟨⟨Nat.le_refl _,atStart,matched⟩,fun _ _ hit => hit.start⟩,fun _ => rfl⟩

theorem sticky_miss (noneHere : ∀ u, At s n u → test u = false) :
    search test true n s = none := by
  rw [miss_iff]
  intro i u hit
  obtain ⟨_,atIndex,yes⟩ := sticky_iff.mp (hit_iff.mpr hit)
  cases (noneHere u atIndex).symm.trans yes

end JsProof.Objects.RegExpUnit
