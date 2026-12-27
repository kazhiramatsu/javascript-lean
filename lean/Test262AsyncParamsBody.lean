import Test262AsyncParamsBound
import Test262AsyncParamsSelect
import Test262AsyncParamsValidate

/-!
ECMA-262 (16th edition), EvaluateBody of async functions and async
generators. Parameter initialization always precedes suspension. A
normal generator call enters the body only on a subsequent next().
A body assertion can fail before the final counter increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncParams

structure Comparison where
  actual : Async.Value
  expected : Async.Value

def Comparison.ok (c : Comparison) := c.actual.same c.expected

theorem Comparison.iff (c : Comparison) :
    c.ok = true ↔ c.actual = c.expected := Async.Value.same_iff _ _

structure Body where
  checks : List Comparison
  fault : Option Fault

def Body.called (b : Body) := if b.fault.isNone then 1 else 0

def compare (g : Globals) (names : List String) (w : World) (x : Check) :
    Except Fault Comparison := do
  let a ← read g names w x.name
  let b ← eval g names w x.expected
  return ⟨a,b⟩

def executeBody (g : Globals) (names : List String) (w : World) : List Check → Body
  | [] => ⟨[],none⟩
  | x::xs =>
    match compare g names w x with
    | .error e => ⟨[],some e⟩
    | .ok c =>
      if c.ok then
        let later := executeBody g names w xs
        {later with checks := c :: later.checks}
      else ⟨[c],some .test⟩

theorem executeBody_iff (g : Globals) (names : List String) (w : World) (xs : List Check) :
    (executeBody g names w xs).fault = none ↔
      ∀ x ∈ xs, ∃ c, compare g names w x = .ok c ∧ c.actual = c.expected := by
  induction xs with
  | nil =>
    exact ⟨fun _ _ member => (nomatch member),fun _ => rfl⟩
  | cons x xs ih =>
    rw [executeBody,List.forall_mem_cons]
    cases test : compare g names w x with
    | error =>
      constructor
      · intro h; cases h
      · rintro ⟨⟨_,bad,_⟩,_⟩; cases bad
    | ok c =>
      dsimp only
      cases same : c.ok with
      | true =>
        constructor
        · exact fun h => ⟨⟨c,rfl,c.iff.mp same⟩,ih.mp h⟩
        · exact fun h => ih.mpr h.2
      | false =>
        constructor
        · intro h; cases h
        · rintro ⟨⟨_,eq,actual⟩,_⟩
          cases eq
          cases same.symm.trans (c.iff.mpr actual)

inductive Stage where
  | initFailed (error : Fault)
  | suspended
  | advanced (body : Body)
  | ordinary (body : Body)

def Stage.entered : Stage → Bool
  | .advanced _ | .ordinary _ => true
  | _ => false

def Stage.count : Stage → Nat
  | .advanced b | .ordinary b => b.called
  | _ => 0

def Program.body (p : Program) (w : World) :=
  executeBody p.globals p.definition.names w p.definition.checks

def Program.stage (p : Program) (b : Binding) : Stage :=
  match b.fault with
  | some e => .initFailed e
  | none =>
    if p.form.generator then
      if p.isAsync then .advanced (p.body b.world) else .suspended
    else .ordinary (p.body b.world)

theorem entered_iff (p : Program) (b : Binding) :
    (p.stage b).entered = true ↔ b.fault = none ∧ (p.form.generator = false ∨ p.isAsync = true) := by
  unfold Program.stage
  cases b.fault <;> cases p.form.generator <;> cases p.isAsync
  all_goals first
    | exact ⟨fun _ => ⟨rfl,.inl rfl⟩,fun _ => rfl⟩
    | exact ⟨fun _ => ⟨rfl,.inr rfl⟩,fun _ => rfl⟩
    | constructor
      · intro h; cases h
      · intro h; cases h.1
    | constructor
      · intro h; cases h
      · rintro ⟨_,(flag|flag)⟩ <;> cases flag

theorem count_bound (s : Stage) : s.count ≤ 1 := by
  cases s with
  | advanced b | ordinary b => cases b with
    | mk checks fault => cases fault <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
  | _ => exact Nat.zero_le _

def Program.instantiate (p : Program) (vs : List Async.Value) :=
  AsyncParams.instantiate p.globals p.definition.names {} p.definition.params vs

structure Evaluation where
  inputs : List Async.Value
  bound : Binding

def evaluate (p : Program) : Option Evaluation := do
  let .object 4 ← select p.form p.definition.params | none
  let .ok inputs := arguments p.globals p.args | none
  return ⟨inputs,p.instantiate inputs⟩

theorem evaluation_iff (p : Program) (e : Evaluation) :
    evaluate p = some e ↔
      arguments p.globals p.args = .ok e.inputs ∧
      Instantiates p.globals p.definition.names {} p.definition.params e.inputs e.bound := by
  rw [evaluate,selected,instantiates]
  dsimp only [Bind.bind,Option.bind]
  rcases e with ⟨inputs,bound⟩
  cases arguments p.globals p.args with
  | error =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | ok vs =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨h,b⟩
      dsimp only at h b
      cases h
      cases b
      rfl

end JsProof.Test262.AsyncParams
