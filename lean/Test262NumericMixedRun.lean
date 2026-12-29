import Test262NumericMixedBuild

/-!
All 35 by 10 observations, including the actual argument string and sign of each result. The premise is restricted to the concrete radix and magnitude at each call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericMixed
open JsProof.Values
open NumericPrefix (Policy)
open NumericSpaces (checks Steps sequence entry)
open NumericRadix (Event signed)

def event (p : Program) (i j : Nat) (s : Store) : Event := ⟨s.str,i,neg p j,s.num⟩

def attempt (p : Program) (i j : Nat) : Bool :=
  match result p i j with
  | some s => (event p i j s).check
  | none => false

def Computed (p : Program) (i j : Nat) :=
  ∃ s, Finished p i j s ∧ (event p i j s).Good

theorem computed_iff : attempt p i j = true ↔ Computed p i j := by
  rw [attempt,Computed]
  constructor
  · intro ok
    split at ok
    next s hit => exact ⟨s,result_iff.mp hit,Event.checked.mp ok⟩
    next => cases ok
  · rintro ⟨s,hit,good⟩
    rw [result_iff.mpr hit]
    exact Event.checked.mpr good

def ready (p : Program) : Bool := decide (p.even.length = 35 ∧ p.odd.length = 35)
def row (p : Program) (i : Nat) := checks (attempt p i) 0 10
def Row (p : Program) (i : Nat) := Steps (Computed p i) 10 0
def Good (p : Program) := ready p = true ∧ Steps (Row p) 37 2

theorem row_iff (p : Program) (i : Nat) : row p i = true ↔ Row p i :=
  sequence _ _ 0 10 (by decide) (fun _ => computed_iff)

def approved (p : Program) : Bool := ready p && checks (row p) 2 35

theorem approved_iff : approved p = true ↔ Good p := by
  rw [approved,Bool.and_eq_true]
  exact and_congr Iff.rfl (sequence _ _ 2 35 (by decide) (row_iff p))

def Assumes (p : Program) (a : Policy) :=
  ∀ i, 2 ≤ i → i ≤ 36 → ∀ j, j < 10 → ∀ s, Finished p i j s → (event p i j s).Exact a

theorem exact_choice (p : Program) : Assumes p NumericPrefix.literal :=
  fun _ _ _ _ _ _ _ => Event.literal_exact _

def Called (p : Program) (a : Policy) (i j : Nat) : Prop :=
  ∃ s, Finished p i j s ∧
    (event p i j s).call.Effect a (signed (neg p j) s.num)

def All (p : Program) (a : Policy) :=
  Steps (fun i => Steps (Called p a i) 10 0) 37 2

theorem Good.request (ok : Good p) (lo : 2 ≤ i) (hi : i ≤ 36) (jlt : j < 10) :
    Computed p i j :=
  (ok.2.bounds.2 i lo (Nat.lt_succ_of_le hi)).bounds.2 j (Nat.zero_le _) jlt

theorem calls (ok : Good p) (a : Assumes p policy) : All p policy := by
  refine Steps.complete _ 2 35 (by decide) ?_
  intro i lo hi
  have upper : i ≤ 36 := Nat.le_of_lt_succ hi
  refine Steps.complete _ 0 10 (by decide) ?_
  intro j _ lt
  obtain ⟨s,f,g⟩ := ok.request lo upper lt
  exact ⟨s,f,Event.invocation g (a _ lo upper _ lt _ f)⟩

theorem discretionary (ok : Good p) :
    ∃ s, Finished p 3 0 s ∧
      (event p 3 0 s).call.eval NumericPrefix.reject = none ∧
      (event p 3 0 s).call.eval NumericPrefix.literal = some (Number.ofNat s.num) := by
  obtain ⟨s,f,g⟩ := ok.request (i:=3) (j:=0) (by decide) (by decide) (by decide)
  have no : ¬ NumericPrefix.prescribed (event p 3 0 s).r s.num := by
    change ¬ NumericPrefix.prescribed 3 s.num
    intro h
    rcases h with h|h|h|h|h|⟨h,_⟩ <;> cases h
  have eq : neg p 0 = false := by cases p; unfold neg; rw [show decide (0%2 ≠ 0) = false from rfl,Bool.and_false]
  have exact := Event.observed g (Event.literal_exact _)
  change (event p 3 0 s).call.eval NumericPrefix.literal = some (signed (neg p 0) s.num) at exact
  rw [eq] at exact
  exact ⟨s,f,Event.not_prescribed g no,exact⟩

theorem refuses_reject (ok : Good p) : ¬ All p NumericPrefix.reject := by
  intro all
  obtain ⟨s,f,no,_⟩ := discretionary ok
  obtain ⟨t,g,call⟩ := (Steps.bounds all).2 3 (by decide) (by decide) |>.bounds.2 0 (by decide) (by decide)
  cases Option.some.inj ((result_iff.mpr f).symm.trans (result_iff.mpr g))
  cases no.symm.trans (NumericPrefix.Call.eval_iff.mpr call)

end JsProof.Test262.NumericMixed
