import Test262AsyncParamsBody
import Test262AsyncEdgeValue

/-!
Names are checked twice in different scopes. Actual arguments use only
the outer environment. Body and initializer terms can see the parameter
environment, including uninitialized formals.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncParams

theorem outer_value {g : Globals} {x : Term} (known : (Scope.mk g []).readable x = true) :
    ∃ v, eval g [] {} x = .ok v := by
  cases x with
  | read x =>
    change (globalAt g x).isSome = true at known
    change ∃ v, World.global g {} x = .ok v
    unfold World.global
    cases h : globalAt g x with
    | none => rw [h] at known; cases known
    | some k => cases k <;> exact ⟨_,rfl⟩
  | _ => exact ⟨_,rfl⟩

theorem supplied_values {g : Globals} {args : List Term}
    (known : args.all (Scope.mk g []).readable = true) :
    ∃ inputs, arguments g args = .ok inputs := by
  induction args with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at known
    obtain ⟨v,head⟩ := outer_value known.1
    obtain ⟨vs,tail⟩ := ih known.2
    rw [arguments,head,tail]
    exact ⟨v::vs,rfl⟩

theorem evaluation_exists {p : Program} (valid : p.valid = true) :
    ∃ e, evaluate p = some e := by
  obtain ⟨vs,supplied⟩ := supplied_values (valid_bounds valid).2.2
  exact ⟨⟨vs,p.instantiate vs⟩,(evaluation_iff _ _).mpr ⟨supplied,instantiates.mpr rfl⟩⟩

def Target.actual (p : Program) (w : World) : Target → Nat
  | .length => arity p.definition.params
  | .global x => hits x w.writes

def compareEffect (p : Program) (w : World) : Target × Nat → Bool
  | (.length,n) => (length p.form p.definition.params).any (fun v => v.same (number n))
  | (.global x,n) => (number (hits x w.writes)).same (number n)

def countOK (p : Program) (e : Evaluation) : Bool :=
  (number (p.stage e.bound).count).same (number p.expectedCount)

def observed (p : Program) (e : Evaluation) : Bool :=
  p.effects.all (compareEffect p e.bound.world)

theorem number_iff {n m : Nat} (a : n ≤ 2^53) (b : m ≤ 2^53) :
    (number n).same (number m) = true ↔ n = m := by
  have iff := AsyncEdge.same_iff (a := some n) (b := some m) a b
  exact ⟨fun h => Option.some.inj (iff.mp h),fun h => iff.mpr (congrArg some h)⟩

theorem count_iff {p : Program} (valid : p.valid = true) (e : Evaluation) :
    countOK p e = true ↔ (p.stage e.bound).count = p.expectedCount := by
  have bounds := (valid_bounds valid).1
  rw [Program.bounds,Bool.and_eq_true,Bool.and_eq_true] at bounds
  exact number_iff (Nat.le_trans (count_bound _) (by decide)) (of_decide_eq_true bounds.1.2)

private theorem all_true {α : Type} {xs : List α} {f : α → Bool} :
    xs.all f = true ↔ ∀ x ∈ xs, f x = true := by
  induction xs with
  | nil => exact ⟨fun _ _ m => (nomatch m),fun _ => rfl⟩
  | cons x xs ih => rw [List.all_cons,Bool.and_eq_true,List.forall_mem_cons,ih]

theorem effect_iff {p : Program} {e : Evaluation} (valid : p.valid = true)
    (evaluated : evaluate p = some e) {item : Target × Nat} (member : item ∈ p.effects) :
    compareEffect p e.bound.world item = true ↔ item.1.actual p e.bound.world = item.2 := by
  have bounds := (valid_bounds valid).1
  rw [Program.bounds,Bool.and_eq_true] at bounds
  have exactN : item.2 ≤ 2^53 := of_decide_eq_true (all_true.mp bounds.2 item member)
  have lengthBound := (valid_names valid).1
  have ready := ((evaluation_iff _ _).mp evaluated).2
  rcases item with ⟨(_|x),n⟩
  · rw [compareEffect,read_length,Option.any_some]
    exact number_iff (Nat.le_trans (arity_le _) lengthBound) exactN
  · exact number_iff (ready.precise lengthBound x) exactN

theorem observed_iff {p : Program} {e : Evaluation} (valid : p.valid = true)
    (evaluated : evaluate p = some e) :
    observed p e = true ↔
      ∀ item ∈ p.effects, item.1.actual p e.bound.world = item.2 := by
  rw [observed,all_true]
  exact ⟨fun all item mem => (effect_iff valid evaluated mem).mp (all item mem),
    fun all item mem => (effect_iff valid evaluated mem).mpr (all item mem)⟩

end JsProof.Test262.AsyncParams
