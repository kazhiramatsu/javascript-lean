import Test262TypedArrayDeletePrototype

/-! The constructor precedes an optional ordinary property write and the
requested buffer detach. The ordinary heap projection starts fresh at
each invocation. An actual detach changes only the buffer state here. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDelete
open Objects
open TypedArrayOrdinary (Action Store Steps legal permits)
open Values (Text Datum)

inductive Edit where
  | fixed (action : Action)
  | assignKey (parent : Bool)
  | getterKey
  deriving Repr, Lean.ToExpr

def Edit.action (arg : Text) : Edit → Action
  | .fixed a => a
  | .assignKey parent =>
    .property parent .formal (.put (.text arg)) (.normal (TypedArrayOrdinary.flag true))
  | .getterKey => .property false .formal (.define (.function false (.literal (.text arg))))
      (.normal .undef)

inductive Instruction where
  | change (edit : Edit)
  | delete (ref : TypedArrayOrdinary.Reference) (expected : Objects.Completion Bool)
  deriving Repr, Lean.ToExpr

structure Program where
  initial : Seed
  keys : Option (List Text)
  sample : TypedArrayIndex.Sample
  sweep : Bool
  before : List Action
  body : List Instruction
  deriving Repr, Lean.ToExpr

def Program.detach (p : Program) := p.sample.detached

def Program.prologue (p : Program) :=
  if p.detach then p.before ++ [.detach] else p.before

def enter (p : Program) : Option Store := do
  let h ← seed p.initial
  if p.prologue.all (permits []) then
    let t ← TypedArrayOrdinary.run [] h p.prologue
    if t.extra.detached = p.detach then some t else none
  else none

structure Entered (p : Program) (h : Store) : Prop where
  permitted : ∀ a ∈ p.prologue, legal [] a
  host : h.extra.detached = p.detach
  started : ∃ o, Installed {} p.initial o ∧ Installed o p.initial o ∧
    Steps [] (frame o) p.prologue h

theorem entered_iff : enter p = some t ↔ Entered p t := by
  constructor
  · intro ok
    obtain ⟨h,preset,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨o,init,refresh,rfl⟩ := seed_iff.mp preset
    cases yes : p.prologue.all (permits []) with
    | false => rw [yes] at rest;cases rest
    | true =>
      rw [yes] at rest
      obtain ⟨u,run,final⟩ := Assign.bind_some_iff.mp rest
      by_cases host : u.extra.detached = p.detach
      · rw [ite_eq_left host] at final
        cases final
        exact ⟨TypedArrayOrdinary.admitted_iff.mp yes,host,o,init,refresh,
          TypedArrayOrdinary.steps_iff.mp run⟩
      rw [ite_eq_right host] at final;cases final
  · rintro ⟨legalKeys,host,o,initial,repeated,run⟩
    have first : seed p.initial = some (frame o) := seed_iff.mpr ⟨o,initial,repeated,rfl⟩
    rw [enter,first,TypedArrayOrdinary.admitted_iff.mpr legalKeys]
    dsimp only [Bind.bind,Option.bind,ite_true]
    rw [TypedArrayOrdinary.steps_iff.mpr run]
    change (if t.extra.detached = p.detach then some t else none) = some t
    rw [ite_eq_left host]

end JsProof.Test262.TypedArrayDelete
