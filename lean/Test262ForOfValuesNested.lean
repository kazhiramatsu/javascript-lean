import Test262ForOfValuesGenerator

/-!
Each iteration starts a distinct fresh inner cursor. The projected
inner body never refers to the outer state. Count actual next calls,
including the final done of every inner and outer generator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Sequence
structure Row where
  outer : Scalar
  inner : Option (List Scalar)
  deriving DecidableEq

def reset (ys : List Scalar) (x : Scalar) : Row :=
  ⟨x,ordinary ys⟩

def afterInner (_ : Nat) : Scalar := .undef

def grid (xs ys : List Scalar) : Option (List Row) := do
  let out ← execute (reset ys) afterInner xs
  pure out.state.localState.events

theorem row_exact (ys : List Scalar) (x : Scalar) :
    (reset ys x).inner = some ys ∧
    Execution (generator (observe id incremented)) [] (ys.length+1) .undef
      ⟨ready false ys,{}⟩ (finish id incremented {} .undef ys) :=
  ⟨ordinary_exact ys,visits ..⟩

theorem rows (xs ys : List Scalar) :
    grid xs ys = some (xs.map (reset ys)) := by
  rw [grid,execute_exact]
  rfl

inductive Nested (ys : List Scalar) : List Scalar → List Row → Nat → Prop
  | done : Nested ys [] [] 1
  | row :
      Execution (generator (observe id incremented)) [] (ys.length+1) .undef
        ⟨ready false ys,{}⟩ (finish id incremented {} .undef ys) →
      Nested ys xs rs n → Nested ys (x::xs) (⟨x,some ys⟩::rs) (n + ((ys.length+1)+1))

theorem nested_exact (xs ys : List Scalar) :
    Nested ys xs (xs.map (reset ys)) (1 + xs.length * ((ys.length+1)+1)) := by
  induction xs with
  | nil =>
    rw [List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact .done
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc,List.map_cons,reset,ordinary_exact]
    exact .row (row_exact ys x).2 ih

theorem nested_count {xs ys rs n} (h : Nested ys xs rs n) :
    rs.length = xs.length ∧ n = 1 + xs.length * ((ys.length+1)+1) ∧
      ∀ r ∈ rs, r.inner = some ys := by
  induction h with
  | done =>
    rw [List.length_nil,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact ⟨rfl,rfl,fun _ h => by cases h⟩
  | row _ _ ih =>
    obtain ⟨length,n,all⟩ := ih
    rw [List.length_cons,List.length_cons,length,n,Nat.succ_mul]
    refine ⟨rfl,?_,?_⟩
    · simp only [Nat.add_assoc]
    intro r mem
    cases mem with
    | head => rfl
    | tail _ rest => exact all r rest

end JsProof.Test262.ForOf.Sequence
