import Test262RegExpBorrowInstall

/-! Native exec checks the internal slot before converting its input.
Native test requires an object, converts the subject, and then uses
the receiver's current exec. A normal return cannot prove this catch. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBorrow
open Objects
open Values (Text)
open StringScripts (World)
open RegExpCursor (Method)
open RegExpSteps (ops)

def empty : RegExpCore.Slots := fun _ => none
def library := RegExpCore.dispatch ops empty StringMatchIterator.builtinExec

theorem exec_rejects (h : World) (v arg : Objects.Value) :
    RegExpCore.exec ops empty h v arg = some (.typeError,h) := by
  cases v <;> rfl

theorem test_object (valid : Text.Representable s)
    (missing : RegExpExec.Read library h i RegExpExec.execKey (.normal .undef,h)) :
    RegExpUnit.test library h (.object i) (Strings.Composition.text s) = some (.typeError,h) := by
  rw [RegExpUnit.test,Strings.Composition.as_text valid]
  have hit : RegExpExec.run library h i s = some (.typeError,h) :=
    RegExpExec.run_iff.mpr (.normal missing (.unbranded rfl rfl))
  dsimp only [Outcome.after,Bind.bind,Option.bind,Outcome.bind]
  rw [hit]

theorem test_primitive (h : World) (d : Values.Datum) (arg : Objects.Value) :
    RegExpUnit.test library h (.primitive d) arg = some (.typeError,h) := rfl

def failure {α : Type} : Option (Outcome StringScripts.State α) → Option World
  | some (.typeError,h) => some h
  | _ => none

theorem failure_iff {α : Type} {result : Option (Outcome StringScripts.State α)} :
    failure result = some h ↔ result = some (.typeError,h) := by
  constructor
  · intro ok
    unfold failure at ok
    split at ok
    next => cases ok;rfl
    next => cases ok
  · intro eq;rw [eq];rfl

def invoke (m : Method) (h : World) (v : Objects.Value) (s : Text) :=
  match m with
  | .exec => failure (RegExpCore.exec ops empty h v (.primitive (.text s)))
  | .test => failure (RegExpUnit.test library h v (.primitive (.text s)))

def Rejected (m : Method) (h : World) (v : Objects.Value) (s : Text) (t : World) : Prop :=
  match m with
  | .exec => RegExpCore.exec ops empty h v (.primitive (.text s)) = some ((Objects.Completion.typeError : Objects.Completion RegExpCore.AnswerId),t)
  | .test => RegExpUnit.test library h v (.primitive (.text s)) = some ((Objects.Completion.typeError : Objects.Completion Bool),t)

theorem rejected_iff : invoke m h v s = some t ↔ Rejected m h v s t := by
  cases m <;> exact failure_iff

structure Program where
  subject : Subject
  method : Method
  text : Text
  expected : Bool
  deriving Lean.ToExpr

def execute (p : Program) : Option World := do
  let (v,h) ← setup p.method p.subject
  let t ← invoke p.method h v p.text
  catchError t p.expected

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ v h t u, Bound p.method p.subject v h ∧ Rejected p.method h v p.text t ∧
    Caught t p.expected u ∧ p.expected = true

theorem verified (ok : check p = true) : Verified p := by
  cases ran : execute p with
  | none => rw [check,ran] at ok;cases ok
  | some u =>
    obtain ⟨⟨v,h⟩,begin,rest⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨t,call,finish⟩ := Assign.bind_some_iff.mp rest
    exact ⟨v,h,t,u,bound begin,rejected_iff.mp call,caught finish,catches_real_error finish⟩

end JsProof.Test262.RegExpBorrow
