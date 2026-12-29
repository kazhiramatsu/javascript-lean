import ObjectModel

/-!
ECMA-262 (2025) §§27.5.3.2–3. Separate internal slots, brand,
and re-entrancy from the operation used to execute a suspended body.
The caller supplies the transitions for a completed generator and a
suspended generator. Unsupported body transitions yield none.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.Generator

inductive Phase where
  | suspendedStart | suspendedYield | executing | completed
  deriving Repr, DecidableEq

/-- The brand type can represent the empty brand as a value. Missing
the slot entirely is a separate state, checked before a comparison. -/
inductive Slots (B C : Type) where
  | noState
  | noBrand
  | present (brand : B) (phase : Phase) (context : C)

structure Located (C : Type) where
  address : ObjectId
  phase : Phase
  context : C

variable {B C S A : Type} [DecidableEq B]

def validate (lookup : ObjectId → Slots B C) (brand : B) :
    Value → Completion (Located C)
  | .object i =>
    match lookup i with
    | .present actual phase context =>
      if actual = brand ∧ phase ≠ .executing then .normal ⟨i,phase,context⟩
      else .typeError
    | _ => .typeError
  | _ => .typeError

def Valid (lookup : ObjectId → Slots B C) (brand : B) (receiver : Value)
    (hit : Located C) : Prop :=
  receiver = .object hit.address ∧
  lookup hit.address = .present brand hit.phase hit.context ∧
  hit.phase ≠ .executing

variable {lookup : ObjectId → Slots B C} {brand : B} {receiver : Value} {hit : Located C}

theorem valid_iff : validate lookup brand receiver = .normal hit ↔
    Valid lookup brand receiver hit := by
  constructor
  · intro ok
    cases receiver with
    | object i =>
      rw [validate] at ok
      cases loc : lookup i with
      | present b phase c =>
        rw [loc] at ok
        dsimp only at ok
        split at ok
        next yes =>
          cases ok
          exact ⟨rfl,yes.1 ▸ loc,yes.2⟩
        next => cases ok
      | _ => rw [loc] at ok;cases ok
    | _ => cases ok
  · rintro ⟨rfl,slots,ready⟩
    rw [validate,slots]
    dsimp only
    rw [ite_eq_left ⟨rfl,ready⟩]

theorem refused_iff : validate lookup brand receiver = .typeError ↔
    ¬ ∃ hit, Valid lookup brand receiver hit := by
  constructor
  · rintro bad ⟨hit,ok⟩
    rw [valid_iff.mpr ok] at bad
    cases bad
  · intro no
    cases receiver with
    | object i =>
      rw [validate]
      cases slot : lookup i with
      | present b p c =>
        dsimp only
        rw [ite_eq_right]
        rintro ⟨rfl,ready⟩
        exact no ⟨⟨i,p,c⟩,rfl,slot,ready⟩
      | _ => rfl
    | _ => rfl

structure Steps (B C S A : Type) where
  slot : S → ObjectId → Slots B C
  done : S → Located C → Option (Completion A × S)
  start : S → Located C → Option (Completion A × S)

def resume (ops : Steps B C S A) (s : S) (brand : B) (receiver : Value) :
    Option (Completion A × S) :=
  match validate (ops.slot s) brand receiver with
  | .typeError => some (.typeError,s)
  | .throwValue _ => none
  | .normal g =>
    if g.phase = .completed then ops.done s g else ops.start s g

inductive Resumed (ops : Steps B C S A) (s : S) (brand : B) (receiver : Value) :
    Completion A × S → Prop
  | denied : (¬ ∃ hit, Valid (ops.slot s) brand receiver hit) →
      Resumed ops s brand receiver (.typeError,s)
  | closed : Valid (ops.slot s) brand receiver g → g.phase = .completed →
      ops.done s g = some result → Resumed ops s brand receiver result
  | enter : Valid (ops.slot s) brand receiver g → g.phase ≠ .completed →
      ops.start s g = some result → Resumed ops s brand receiver result

variable {ops : Steps B C S A} {s : S} {out : Completion A × S}

theorem resume_iff : resume ops s brand receiver = some out ↔
    Resumed ops s brand receiver out := by
  constructor
  · intro ok
    rw [resume] at ok
    cases choice : validate (ops.slot s) brand receiver <;> rw [choice] at ok
    case normal g =>
      dsimp only at ok
      split at ok
      next yes => exact .closed (valid_iff.mp choice) yes ok
      next no => exact .enter (valid_iff.mp choice) no ok
    case typeError => cases ok;exact .denied (refused_iff.mp choice)
    case throwValue => cases ok
  · intro ok
    cases ok with
    | denied no => rw [resume,refused_iff.mpr no]
    | closed valid done finish =>
      rw [resume,valid_iff.mpr valid]
      dsimp only
      rw [ite_eq_left done,finish]
    | enter valid alive run =>
      rw [resume,valid_iff.mpr valid]
      dsimp only
      rw [ite_eq_right alive,run]

theorem Resumed.unique (ran : Resumed ops s brand receiver out)
    (other : Resumed ops s brand receiver t) : out = t :=
  Option.some.inj ((resume_iff.mpr ran).symm.trans (resume_iff.mpr other))

omit [DecidableEq B] in
theorem executing (h : ops.slot s i = .present b .executing c) :
    Resumed ops s brand (.object i) (.typeError,s) := by
  apply Resumed.denied
  rintro ⟨⟨j,p,x⟩,eq,slot,ready⟩
  cases eq
  dsimp only at slot
  rw [h] at slot
  cases slot
  exact ready rfl

end JsProof.Objects.Generator
