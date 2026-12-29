import Test262NumberGlobalsMemory

/-!
For a successful var initializer the statement completion is empty, so UpdateEmpty retains the previous Script value. An assignment expression returns the RHS even when Set returns false in non-strict code. A false if condition without else yields undefined.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberGlobals
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object Descriptor Heap Calls Outcome)
open AnnexProperty (allowed permit)

inductive Expr where
  | number (n : Nat)
  | boolean (b : Bool)
  | text (s : Text)
  | access (x : Target)
  deriving Lean.ToExpr

def Expr.value : Expr → V
  | .number n => num n
  | .boolean b => flag b
  | .text s => .primitive (.text s)
  | .access x => x.current

inductive Evaluated (call : Calls Unit) (h : Store) : Expr → V → Prop
  | number : Evaluated call h (.number n) (num n)
  | boolean : Evaluated call h (.boolean b) (flag b)
  | text : Evaluated call h (.text s) (.primitive (.text s))
  | access : Load call h x v → Evaluated call h (.access x) v

theorem evaluate_iff : Evaluated call initial e v ↔ e.value = v := by
  constructor
  · intro ok
    cases ok with
    | access found =>
      have eq := (Objects.get_iff.mp (load call _).2).symm.trans (Objects.get_iff.mp found.2)
      cases eq; rfl
    | _ => rfl
  · rintro rfl
    cases e with
    | number => exact .number
    | boolean => exact .boolean
    | text => exact .text
    | access => exact .access (load ..)

inductive Statement where
  | bare (x : Binding)
  | initialized (x : Binding) (rhs : Expr)
  | assign (x : Target) (rhs : Expr)
  | ensure (x : Target) (rhs : Expr)
  deriving Lean.ToExpr

def Statement.writes : Statement → Bool
  | .bare _ | .ensure .. => false
  | .initialized .. | .assign .. => true

inductive Step (call : Calls Unit) (mode : Bool) (h : Store) (prev : V) :
    Statement → V → Store → Prop where
  | bare : Step call mode h prev (.bare x) prev h
  | initialized : Resolves call h (.global x) → Evaluated call h e rhs →
      Write call h mode (.global x) rhs (.normal rhs,t) →
      Step call mode h prev (.initialized x e) prev t
  | assign : Resolves call h x → Evaluated call h e rhs →
      Write call h mode x rhs (.normal rhs,t) →
      Step call mode h prev (.assign x e) rhs t
  | ensure : Load call h x left → Evaluated call h e right →
      ObjectBox.strict left right = false → Step call mode h prev (.ensure x e) .undef h

def step (mode : Bool) (prev : V) : Statement → Option V
  | .bare _ => some prev
  | .initialized .. => if mode then none else some prev
  | .assign _ rhs => if mode then none else some rhs.value
  | .ensure x rhs => if ObjectBox.strict x.current rhs.value then none else some .undef

theorem step_iff : Step call mode initial prev s next t ↔ step mode prev s = some next ∧ t = initial := by
  constructor
  · intro ok
    cases ok with
    | bare => exact ⟨rfl,rfl⟩
    | initialized _ _ write =>
      have eq := write_iff.mp write
      cases mode <;> cases eq
      exact ⟨rfl,rfl⟩
    | assign _ read write =>
      have eq := write_iff.mp write
      cases mode <;> cases eq
      exact ⟨congrArg some (evaluate_iff.mp read),rfl⟩
    | ensure left right differs =>
      have l := evaluate_iff.mp (Evaluated.access left)
      have r := evaluate_iff.mp right
      rw [← l,← r] at differs
      rw [step,ite_eq_right (by exact Bool.not_eq_true _ |>.mpr differs)]
      exact ⟨rfl,rfl⟩
  · rintro ⟨ok,rfl⟩
    cases s with
    | bare => cases ok; exact .bare
    | initialized =>
      cases mode <;> cases ok
      exact .initialized (resolves call _) (evaluate_iff.mpr rfl) (sloppy call _ _)
    | assign =>
      cases mode <;> cases ok
      exact .assign (resolves call _) (evaluate_iff.mpr rfl) (sloppy call _ _)
    | ensure x rhs =>
      rw [step] at ok
      cases cmp : ObjectBox.strict x.current rhs.value <;> rw [cmp] at ok <;> cases ok
      exact .ensure (load call _) (evaluate_iff.mpr rfl) cmp

theorem strict_forbids (ok : Step call true initial prev s next t) : s.writes = false := by
  have done := (step_iff.mp ok).1
  cases s with
  | initialized | assign => cases done
  | _ => rfl

def Attempt (call : Calls Unit) (s : Statement) :=
  ∃ x e, (s = .assign x e ∨ ∃ name, x = .global name ∧ s = .initialized name e) ∧
    Resolves call initial x ∧ Evaluated call initial e e.value ∧
    Write call initial true x e.value (.typeError,initial)

theorem strict_throws (call : Calls Unit) (yes : s.writes = true) : Attempt call s := by
  cases s with
  | initialized x e =>
    exact ⟨.global x,e,.inr ⟨x,rfl,rfl⟩,resolves call _,evaluate_iff.mpr rfl,strict ..⟩
  | assign x e =>
    exact ⟨x,e,.inl rfl,resolves call _,evaluate_iff.mpr rfl,strict ..⟩
  | _ => cases yes

end JsProof.Test262.NumberGlobals
