import Test262AtomicWaitReceiverStorage

/-!
The expression passed as the receiver controls validation. An unused view created by the callback does not override an explicit new Uint32Array() argument.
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

inductive Bare where
  | object | null | undef | yes | no | string | infinity | symbol
  deriving Lean.ToExpr, Repr

def Bare.label : Bare → String
  | .object => "{}"
  | .null => "null"
  | .undef => "undefined"
  | .yes => "true"
  | .no => "false"
  | .string => "\"***string***\""
  | .infinity => "Number.NEGATIVE_INFINITY"
  | .symbol => "Symbol(\"***symbol***\")"

inductive Receiver where
  | other (value : Bare)
  | bound (name : Name)
  | localView
  | empty (element : Element)
  | over (shared : Bool) (element : Element)
  deriving Lean.ToExpr, Repr

def Receiver.label : Receiver → String
  | .other value => value.label
  | .bound name => name.label
  | .localView => "view"
  | .empty e => "new " ++ e.name ++ "()"
  | .over shared e => "new " ++ e.name ++ (if shared then "(sab)" else "(nonsab)")

inductive Actual where
  | other (value : Bare)
  | typed (spec : ArraySpec) (off : Bool)

def Actual.target : Actual → Target
  | .other _ => ⟨none,false⟩
  | .typed a off => a.target off

def Receiver.resolve (ctx : Context) (fresh : Option ArraySpec) : Receiver → Option Actual
  | .other value => some (.other value)
  | .bound name => do
    let .view id a := ctx.setup | none
    guard (name = id)
    pure (.typed a ctx.detached)
  | .localView => do pure (.typed (← fresh) false)
  | .empty e => some (.typed ⟨e,false,0⟩ false)
  | .over shared e => do
    let .buffer actual size := ctx.setup | none
    guard (shared = actual)
    pure (.typed (← backed actual size e) false)

theorem resolves (ok : Receiver.resolve ctx fresh (.over shared e) = some actual) :
    ∃ size a, ctx.setup = .buffer shared size ∧ actual = .typed a false ∧
    a.element = e ∧ a.shared = shared ∧ a.fixed.size = size := by
  unfold Receiver.resolve at ok
  cases setup : ctx.setup <;> rw [setup] at ok
  · cases ok
  · rename_i real size
    by_cases eq : shared = real
    · cases eq
      obtain ⟨_,_,tail⟩ := unpack ok
      obtain ⟨a,ready,done⟩ := unpack tail
      cases done
      exact ⟨size,a,rfl,rfl,capacity ready⟩
    · simp only [guard,eq] at ok
      cases ok
  · cases ok

theorem unchanged_view {id : Name}
    (bound : ctx.setup = .view id a)
    (ok : Receiver.resolve ctx fresh (.bound id) = some actual) :
    actual = .typed a ctx.detached := by
  unfold Receiver.resolve at ok
  rw [bound] at ok
  obtain ⟨_,_,done⟩ := unpack ok
  cases done; rfl

def Actual.Reason (op : AtomicAccess.Op) : Actual → Prop
  | .other _ => True
  | .typed a off =>
    off = true ∨ (a.element ≠ .int32 ∧ a.element ≠ .bigInt64) ∨
      (op.waits = true ∧ a.shared = false)

theorem reason_iff (op : AtomicAccess.Op) (wait : op.waitable = true) (v : Actual) :
    AtomicAccess.validate op v.target = none ↔ v.Reason op := by
  cases v with
  | other _ => exact ⟨fun _ => True.intro,fun _ => rfl⟩
  | typed a detached =>
    cases detached
    · exact ⟨fun ok => Or.inr ((denied op wait a).mp ok),
        fun r => (denied op wait a).mpr (r.resolve_left (by decide))⟩
    · exact ⟨fun _ => Or.inl rfl,fun _ => a.detached.2.2.2 op⟩

theorem Actual.stops {op : AtomicAccess.Op} {v : Actual} (wait : op.waitable = true) (bad : v.Reason op)
    (request : Request S) (resume : Location → S → Except Fault A × S) (s : S) :
    AtomicAccess.invoke op v.target request resume s = (.error .typeError,s) := by
  exact AtomicAccess.stopped
    (AtomicAccess.before_index ((reason_iff _ wait _).mpr bad) request s) resume

end JsProof.Test262.AtomicWaitReceiver
