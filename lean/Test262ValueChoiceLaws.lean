import Test262ValueChoiceStep

/-!
Characterize nullishness, selected results and heap preservation. The pure specialization links this evaluator directly to Values.Interpreter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ValueChoice
open Values (Tree Logical Output Interpreter)
open GeneratorMeta (V flag)
open Objects (Heap Outcome)
open Objects.Compound (chain)
open Objects.Properties (truthy)

variable {A S : Type} {read : Action S A} {a b : Tree A} {h t : Heap S} {v : V}

theorem absent (v : V) :
    right .coalesce v = true ↔ v = .primitive .null ∨ v = .undef := by
  cases v with
  | primitive d =>
    cases d with
    | null => exact ⟨fun _ => Or.inl rfl,fun _ => rfl⟩
    | undef => exact ⟨fun _ => Or.inr rfl,fun _ => rfl⟩
    | _ =>
      constructor
      · intro e; cases e
      · rintro (e | e) <;> cases e
  | object _ | symbol _ =>
    constructor
    · intro e; cases e
    · rintro (e | e) <;> cases e

theorem held (head : eval read a h = some (.normal v,t)) (op : Logical)
    (skip : right op v = false) (rest : Tree A) :
    eval read (.bin op a rest) h = some (.normal v,t) := by
  rw [eval,head]
  change (if right op v then eval read rest t else _) = _
  rw [skip]; rfl

theorem forwarded (head : eval read a h = some (.normal v,t)) (op : Logical)
    (use : right op v = true) (rest : Tree A) :
    eval read (.bin op a rest) h = eval read rest t := by
  rw [eval,head]
  change (if right op v then eval read rest t else _) = _
  rw [use]; rfl

theorem coalesce_keeps (head : eval read a h = some (.normal v,t))
    (present : v ≠ .primitive .null) (defined : v ≠ .undef) (rest : Tree A) :
    eval read (.bin .coalesce a rest) h = some (.normal v,t) := by
  apply held head
  cases e : right .coalesce v with
  | false => rfl
  | true =>
    rcases (absent v).mp e with n | u
    · exact False.elim (present n)
    · exact False.elim (defined u)

theorem interrupted (head : eval read a h = some (.throwValue v,t))
    (op : Logical) (r y n : Tree A) :
    eval read (.bin op a r) h = some (.throwValue v,t) ∧
    eval read (.cond a y n) h = some (.throwValue v,t) ∧
    eval read (.neg a) h = some (.throwValue v,t) := by
  refine ⟨?_,?_,?_⟩ <;> rw [eval,head] <;> rfl

theorem test (head : eval read a h = some (.normal v,t)) (y n : Tree A) :
    eval read (.cond a y n) h = eval read (if truthy v then y else n) t := by
  rw [eval,head]
  change (if truthy v then eval read y t else eval read n t) = _
  cases truthy v <;> rfl

def pureInterpreter (f : A → V) : Interpreter A V :=
  ⟨fun a => view (f a),flag⟩

/-- The old pure interpreter agrees on every tree whose individual
reads are pure in the starting state. Reads outside the tree can have
arbitrary effects. No axiom equates an unsupported read with a throw. -/
theorem pure_agrees (f : A → V) (p : A → Bool)
    (reads : ∀ a, p a = true → read a h = some (.normal (f a),h))
    {e : Tree A} (safe : e.all p = true) :
    ∃ v, eval read e h = some (.normal v,h) ∧ (pureInterpreter f).eval e = view v := by
  induction e with
  | leaf a => exact ⟨f a,reads a safe,rfl⟩
  | neg e ih =>
    obtain ⟨v,state,pureEq⟩ := ih safe
    refine ⟨invert v,?_,?_⟩
    · rw [eval,state]; rfl
    · rw [Interpreter.eval,pureEq]; rfl
  | bin op l r left rest =>
    rw [Tree.all,Bool.and_eq_true] at safe
    obtain ⟨v,state,pureEq⟩ := left safe.1
    cases take : right op v with
    | false =>
      refine ⟨v,held state op take r,?_⟩
      rw [Interpreter.eval,pureEq]
      unfold right at take
      exact ite_eq_right (fun yes => by rw [yes] at take; cases take)
    | true =>
      obtain ⟨w,written,other⟩ := rest safe.2
      refine ⟨w,(forwarded state op take r).trans written,?_⟩
      rw [Interpreter.eval,pureEq]
      exact (ite_eq_left take).trans other
  | cond c y n tc yes no =>
    rw [Tree.all,Bool.and_eq_true,Bool.and_eq_true] at safe
    obtain ⟨v,state,pureEq⟩ := tc safe.1.1
    rw [test state y n,Interpreter.eval,pureEq]
    change ∃ w, _ ∧ (match some (truthy v) with
      | none => view v
      | some true => (pureInterpreter f).eval y
      | some false => (pureInterpreter f).eval n) = view w
    cases truthy v with
    | true => exact yes safe.1.2
    | false => exact no safe.2

end JsProof.Test262.ValueChoice
