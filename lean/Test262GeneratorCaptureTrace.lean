import Test262GeneratorCaptureNames
import Test262GeneratorCaptureArguments

/-!
An assertion checks object identity or a primitive string/null result.
A setter's normal completion is distinguished from a caught TypeError.
All checks run on the state returned by the preceding closure, including
the actual update of the outer Script variable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorCapture
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii)
open GeneratorEnter (calls)

namespace Names
open AsyncNamedScope (Effect)

def Expect.value (h : World) : Expect → V
  | .literal d => .primitive d
  | .self => .object h.extra.fn

def applyAction (strict : Bool) (h : World) : Action → Option World
  | .check origin want => do
    let v ← probe h origin
    guard (decide (v = want.value h))
    return h
  | .setNull origin catches => do
    let (effect,t) ← set strict h origin (.primitive .null)
    guard (decide ((effect = .typeError) ↔ catches = true))
    return t

inductive Step (strict : Bool) (h : World) : Action → World → Prop where
  | read {want : Expect} : probe h origin = some (want.value h) → Step strict h (.check origin want) h
  | write : set strict h origin (.primitive .null) = some (effect,t) →
      (effect = Effect.typeError ↔ catches = true) → Step strict h (.setNull origin catches) t

theorem step {strict h a t} (ok : applyAction strict h a = some t) : Step strict h a t := by
  cases a with
  | check origin want =>
    rw [applyAction] at ok
    obtain ⟨v,hit,ok⟩ := unpack ok
    obtain ⟨_,same,ok⟩ := unpack ok
    cases ok
    exact .read (hit.trans (congrArg some (of_decide_eq_true (guarded same))))
  | setNull origin catches =>
    rw [applyAction] at ok
    obtain ⟨⟨_,_⟩,hit,ok⟩ := unpack ok
    obtain ⟨_,mode,ok⟩ := unpack ok
    cases ok
    exact .write hit (of_decide_eq_true (guarded mode))

def walk (strict : Bool) (h : World) : List Action → Option World
  | [] => some h
  | c::more => do walk strict (← applyAction strict h c) more

inductive Walk (strict : Bool) : World → List Action → World → Prop where
  | done : Walk strict h [] h
  | next : Step strict h c t → Walk strict t rest u → Walk strict h (c::rest) u

theorem walked {strict h u actions} (ok : walk strict h actions = some u) :
    Walk strict h actions u := by
  induction actions generalizing h with
  | nil => cases ok; exact .done
  | cons c rest ih =>
    rw [walk] at ok
    obtain ⟨_,first,more⟩ := unpack ok
    exact .next (step first) (ih more)

def run (strict : Bool) (p : Plan) : Option World := do
  let h ← prepare p
  let t ← GeneratorEnter.run p.generator runBody h
  walk strict t p.actions

def Checks (strict : Bool) (p : Plan) :=
  ∃ h t u, prepare p = some h ∧ h.extra.parameters = p.withParameters ∧
    h.extra.body = false ∧ GeneratorEnter.Ran runBody h p.generator t ∧
    t.extra.body = true ∧ t.extra.fn = h.extra.fn ∧ t.extra.parameters = h.extra.parameters ∧
    Walk strict t p.actions u

theorem prepared {p h} (ok : prepare p = some h) :
    h.extra.parameters = p.withParameters ∧ h.extra.body = false := by
  rw [prepare,(created ..).1] at ok
  cases ok; exact ⟨rfl,rfl⟩

theorem entered {g h t} (ok : GeneratorEnter.run g runBody h = some t) :
    t.extra.body = true ∧ t.extra.fn = h.extra.fn ∧ t.extra.parameters = h.extra.parameters := by
  cases g <;> cases ok <;> exact ⟨rfl,rfl,rfl⟩

theorem checked {strict p} (ok : (run strict p).isSome = true) : Checks strict p := by
  cases hit : run strict p with
  | none => rw [hit] at ok;cases ok
  | some u =>
    obtain ⟨h,init,hit⟩ := unpack hit
    obtain ⟨t,call,hit⟩ := unpack hit
    obtain ⟨p1,p2⟩ := prepared init
    obtain ⟨t1,t2,t3⟩ := entered call
    exact ⟨_,_,_,init,p1,p2,GeneratorEnter.ran call,t1,t2,t3,walked hit⟩

end Names

inductive Program where
  | arguments (p : ArgumentsCase)
  | named (p : Names.Plan)
  deriving Repr, Lean.ToExpr

inductive Group where
  | arguments | closed | setters
  deriving Repr, Lean.ToExpr, DecidableEq

def Program.group : Program → Group
  | .arguments _ => .arguments
  | .named p => if p.withParameters then .setters else .closed

def valid (strict : Bool) : Program → Bool
  | .arguments p => !strict && Captured.check p
  | .named p => (Names.run strict p).isSome

def Passed (strict : Bool) : Program → Prop
  | .arguments p => strict = false ∧ Captured.Checks p
  | .named p => Names.Checks strict p

theorem verified {strict p} (ok : valid strict p = true) : Passed strict p := by
  cases p with
  | arguments p =>
    obtain ⟨mode,checked⟩ := Bool.and_eq_true_iff.mp ok
    cases strict with
    | false => exact ⟨rfl,Captured.checked checked⟩
    | true => cases mode
  | named p => exact Names.checked ok
end JsProof.Test262.GeneratorCapture
