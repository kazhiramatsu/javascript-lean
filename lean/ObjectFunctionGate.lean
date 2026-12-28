import ObjectFunctionDispatch

/-! Failure paths for call, apply, and bind in ECMA-262 2025
§§20.2.3.1–3. Method inheritance is independent from the target
object's [[Call]]. The ordinary function body and the conversion of
objects to argument lists remain outside this gate. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.FunctionGate

inductive Method where
  | call | apply | bind
  deriving Repr, Lean.ToExpr

def Method.name : Method → String
  | .call => "call"
  | .apply => "apply"
  | .bind => "bind"

def Method.arity : Method → Nat
  | .call | .bind => 1
  | .apply => 2

def arrayInvalid : Value → Bool
  | .object _ | .primitive .null | .primitive .undef => false
  | _ => true

variable {S : Type}

def usable (active : Heap S → ObjectId → Bool) (h : Heap S) : Value → Bool
  | .object i => active h i
  | _ => false

def stopIfIneligible (active : Heap S → ObjectId → Bool) (h : Heap S)
    (arg : Value) (args : List Value) (target : Value) : Method → Option (Outcome S Value)
  | .bind => if usable active h target then none else some (.typeError,h)
  | .call => FunctionDispatch.run active (fun _ _ => none) (fun _ _ _ _ => none)
      h arg (.call args) target
  | .apply => FunctionDispatch.run active (fun _ _ => none) (fun _ _ _ _ => none)
      h arg (.apply (args.head?.getD .undef)) target

def Blocked (active : Heap S → ObjectId → Bool) (h : Heap S)
    (args : List Value) (target : Value) (m : Method) :=
  usable active h target = false ∨
    (m = .apply ∧ arrayInvalid (args.head?.getD .undef) = true)

variable {active : Heap S → ObjectId → Bool} {h : Heap S}
  {arg target : Value} {args : List Value} {m : Method}

theorem not_callable (no : usable active h target = false) :
    stopIfIneligible active h arg args target m = some (.typeError,h) := by
  have missing : ∀ i, target = .object i → active h i = false := by
    rintro i rfl
    exact no
  cases m with
  | bind => rw [stopIfIneligible,no]; rfl
  | _ => exact FunctionDispatch.noncallable missing

theorem apply_checked {id : ObjectId} (yes : active h id = true) :
    stopIfIneligible active h arg args (.object id) .apply = some (.typeError,h) ↔
      arrayInvalid (args.head?.getD .undef) = true := by
  rw [stopIfIneligible,FunctionDispatch.run,yes,ite_eq_left rfl]
  cases args.head?.getD Value.undef with
  | object => constructor <;> intro bad <;> cases bad
  | symbol => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | primitive d =>
    cases d <;> constructor <;> intro step <;> first | rfl | cases step

theorem blocked_iff :
    stopIfIneligible active h arg args target m = some (.typeError,h) ↔
      Blocked active h args target m := by
  cases ready : usable active h target with
  | false => exact ⟨fun _ => .inl ready,fun _ => not_callable ready⟩
  | true =>
    unfold Blocked
    rw [ready]
    cases target with
    | object i =>
      change active h i = true at ready
      cases m with
      | apply =>
        exact ⟨fun ok => .inr ⟨rfl,(apply_checked ready).mp ok⟩,fun check => by
          rcases check with bad | ⟨_,bad⟩
          · cases bad
          · exact (apply_checked ready).mpr bad⟩
      | call =>
        rw [stopIfIneligible,FunctionDispatch.run,ready]
        constructor
        · intro bad; cases bad
        · rintro (bad | ⟨bad,_⟩) <;> cases bad
      | bind =>
        rw [stopIfIneligible,usable,ready]
        constructor
        · intro bad; cases bad
        · rintro (bad | ⟨bad,_⟩) <;> cases bad
    | _ => cases ready

end JsProof.Objects.FunctionGate
