import Test262AtomicWaitReceiverResolve

/-!
The declared method, arguments and receiver determine each TypeError. An index request denotes an arbitrary coercion with effects. No rejected operation starts that request.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWaitReceiver
open Objects.TypedArrays (Element Fixed Witness Capacity)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text)
open AtomicAccess (Target Request Location Fault Read)
open TypedArrayStates (Layout targetId bufferId)

/-- Actual arguments are evaluated before receiver validation. Resolving
the poison binding produces the object, without reading its valueOf. -/
inductive Payload where
  | doubleZero | doublePoison
  | tripleZero | tripleBig | triplePoison
  deriving Lean.ToExpr, Repr

def Payload.arguments : Payload → List AtomicWaitGate.Arg
  | .doubleZero => [.natural 0,.natural 0]
  | .doublePoison => [.trap .simple,.trap .simple]
  | .tripleZero => [.natural 0,.natural 0,.natural 0]
  | .tripleBig => [.natural 0,.bigZero,.natural 0]
  | .triplePoison => [.trap .simple,.trap .simple,.trap .simple]

theorem bound (p : Payload) :
    ∀ x ∈ p.arguments, AtomicWaitGate.Arg.bound (.single true) x = true := by
  apply (Values.checked_all _ _).mp
  cases p <;> rfl

def Payload.label : Payload → String
  | .doubleZero => "0, 0"
  | .doublePoison => "poisoned, poisoned"
  | .tripleZero => "0, 0, 0"
  | .tripleBig => "0, 0n, 0"
  | .triplePoison => "poisoned, poisoned, poisoned"

def ArraySpec.label (a : ArraySpec) : String :=
  let cls := a.element.name
  let gap := if a.element = .bigUint64 then "" else " "
  let buffer := if a.shared then "SharedArrayBuffer" else "ArrayBuffer"
  let scale := if a.count = 1 then "" else " * " ++ toString a.count
  "const view = new " ++ cls ++ "(" ++ gap ++ "new " ++ buffer ++ "(" ++ cls ++
    ".BYTES_PER_ELEMENT" ++ scale ++ ")" ++ gap ++ "); "

structure Probe where
  conditional : Bool
  fresh : Option ArraySpec
  op : AtomicAccess.Op
  receiver : Receiver
  args : Payload
  message : Option Text
  deriving Lean.ToExpr, Repr

def Probe.label (p : Probe) : Option Text :=
  if p.op = .waitAsync then
    let intro := match p.fresh with
      | none => ""
      | some a => a.label
    some ([96] ++ ascii (intro ++ "Atomics.waitAsync(" ++ p.receiver.label ++ ", " ++
      p.args.label ++ ")") ++ [96] ++ ascii " throws a TypeError exception")
  else none

def Probe.valid (ctx : Context) (p : Probe) :=
  p.op.waitable && decide (ctx.announces = decide (p.op = .waitAsync)) &&
    decide (p.message = p.label) &&
    decide (p.conditional = p.fresh.any (fun a => decide (a.element = .float16)))

def Probe.check (ctx : Context) (p : Probe) :=
  p.valid ctx && match p.receiver.resolve ctx p.fresh with
    | some actual => (AtomicAccess.validate p.op actual.target).isNone
    | none => false

structure Probe.Denied (ctx : Context) (p : Probe) : Prop where
  correct : p.valid ctx = true
  waitable : p.op.waitable = true
  target : ∃ actual, p.receiver.resolve ctx p.fresh = some actual ∧ actual.Reason p.op

theorem Probe.valid_op {p : Probe} (ok : p.valid ctx = true) : p.op.waitable = true := by
  exact (Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp
    ((Bool.and_eq_true _ _ |>.mp ok).1)).1)).1

theorem check_iff_denied {p : Probe} : p.check ctx = true ↔ p.Denied ctx := by
  rw [Probe.check,Bool.and_eq_true]
  constructor
  · rintro ⟨correct,got⟩
    have wait := Probe.valid_op correct
    cases resolved : p.receiver.resolve ctx p.fresh with
    | none => rw [resolved] at got; cases got
    | some actual =>
      rw [resolved] at got
      refine ⟨correct,wait,actual,resolved,?_⟩
      exact (reason_iff _ wait _).mp (Option.isNone_iff_eq_none.mp got)
  · rintro ⟨valid,wait,actual,resolved,reason⟩
    refine ⟨valid,?_⟩
    rw [resolved]
    dsimp only
    rw [(reason_iff _ wait _).mpr reason]; rfl

theorem Probe.Denied.early (ok : Probe.Denied ctx p) :
    (∀ x ∈ p.args.arguments, AtomicWaitGate.Arg.bound (.single true) x = true) ∧
    ∃ actual, p.receiver.resolve ctx p.fresh = some actual ∧ actual.Reason p.op ∧
      ∀ (S A : Type) (req : Request S)
        (resume : Location → S → Except Fault A × S) s,
        AtomicAccess.invoke p.op actual.target req resume s = (.error .typeError,s) := by
  obtain ⟨actual,resolved,reason⟩ := ok.target
  exact ⟨bound _,actual,resolved,reason,fun _ _ req resume s =>
    Actual.stops ok.waitable reason req resume s⟩

end JsProof.Test262.AtomicWaitReceiver
