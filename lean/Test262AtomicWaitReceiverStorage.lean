import Test262AtomicWaitGate
import Test262TypedArraySetup

/-!
Fixed views expose a typed-array witness. A private buffer detached by the host preserves the view object and loses its backing block before validation. The live case characterizes every rejected waitable receiver.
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

/-- View names are lexical choices. They never infer an element kind.
The top-level binding i64a can in fact hold a BigUint64Array. -/
inductive Name where
  | i32a | i64a
  deriving Lean.ToExpr, DecidableEq, Repr

def Name.label : Name → String
  | .i32a => "i32a"
  | .i64a => "i64a"

structure ArraySpec where
  element : Element
  shared : Bool
  count : Nat
  deriving Lean.ToExpr, DecidableEq, Repr

def ArraySpec.fixed (a : ArraySpec) : Fixed :=
  ⟨targetId,bufferId,a.element,a.count⟩

def ArraySpec.layout (a : ArraySpec) : Layout :=
  ⟨a.element,0,some a.count⟩

def ArraySpec.slots (a : ArraySpec) (detached : Bool) : Witness :=
  a.layout.record (if detached then .detached else .live a.fixed.size)

def ArraySpec.target (a : ArraySpec) (detached : Bool) : Target :=
  ⟨some (a.slots detached),a.shared⟩

theorem ArraySpec.live (a : ArraySpec) :
    a.slots false = a.fixed.record ∧ (a.slots false).length = some a.count ∧
      a.fixed.view.Fits a.fixed.size := ⟨rfl,a.fixed.length,a.fixed.fits⟩

theorem ArraySpec.detached (a : ArraySpec) :
    (a.slots true).view = (a.slots false).view ∧ (a.slots true).length = none ∧
    (a.slots true).outOfBounds = true ∧
    ∀ op, AtomicAccess.validate op (a.target true) = none := ⟨rfl,rfl,rfl,fun _ => rfl⟩

inductive Setup where
  | plain
  | buffer (shared : Bool) (size : Nat)
  | view (name : Name) (a : ArraySpec)
  deriving Lean.ToExpr, Repr

structure Context where
  announces : Bool
  setup : Setup
  detached : Bool
  deriving Lean.ToExpr, Repr

def Context.ready (ctx : Context) : Bool :=
  if ctx.detached then match ctx.setup with
    | .view _ a => !a.shared
    | _ => false
  else true

structure Transfer (a : ArraySpec) : Prop where
  privateBlock : a.shared = false
  live : (a.slots false).length = some a.count
  host : TypedArraySetup.Detached a.layout a.fixed.size
  sameView : (a.slots true).view = (a.slots false).view
  rejected : ∀ op, AtomicAccess.validate op (a.target true) = none

theorem Context.transfer (ok : Context.ready ctx = true) (detach : ctx.detached = true) :
    ∃ name a, ctx.setup = .view name a ∧ Transfer a := by
  rw [Context.ready,ite_eq_left detach] at ok
  cases sc : ctx.setup with
  | plain | buffer => rw [sc] at ok; cases ok
  | view name a =>
    rw [sc] at ok
    have priv : a.shared = false := by
      cases shared : a.shared
      · rfl
      · dsimp only at ok; rw [shared] at ok; cases ok
    exact ⟨name,a,rfl,priv,a.live.2.1,TypedArraySetup.detach _ _,a.detached.1,a.detached.2.2.2⟩

def backed (shared : Bool) (bytes : Nat) (e : Element) : Option ArraySpec :=
  if bytes % e.bytes = 0 then some ⟨e,shared,bytes/e.bytes⟩ else none

theorem capacity {bytes : Nat} (got : backed shared bytes e = some a) :
    a.element = e ∧ a.shared = shared ∧ a.fixed.size = bytes := by
  unfold backed at got
  split at got
  next divisible =>
    cases got
    refine ⟨rfl,rfl,?_⟩
    change bytes / e.bytes * e.bytes = bytes
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero divisible)
  next => cases got

theorem denied (op : AtomicAccess.Op) (wait : op.waitable = true) (a : ArraySpec) :
    AtomicAccess.validate op (a.target false) = none ↔
      (a.element ≠ .int32 ∧ a.element ≠ .bigInt64) ∨
      (op.waits = true ∧ a.shared = false) := by
  have use : op.accepts a.element =
      decide (a.element = .int32 ∨ a.element = .bigInt64) := by
    cases a.element <;> simp only [AtomicAccess.Op.accepts,wait] <;> rfl
  constructor
  · intro no
    by_cases valid : a.element = .int32 ∨ a.element = .bigInt64
    · have reason : op.waits = true ∧ a.shared = false := by
        by_cases stop : op.waits = true ∧ a.shared = false
        · exact stop
        have shared : op.waits = true → (a.target false).shared = true := by
          intro waiting
          change a.shared = true
          cases sh : a.shared
          · exact False.elim (stop ⟨waiting,sh⟩)
          · rfl
        have yes : AtomicAccess.validate op (a.target false) = some ⟨a.slots false,a.count⟩ :=
          AtomicAccess.checked_iff.mpr ⟨rfl,a.live.2.1,use.trans (decide_eq_true valid),shared⟩
        rw [no] at yes; cases yes
      exact Or.inr reason
    · exact Or.inl ⟨fun h => valid (.inl h), fun h => valid (.inr h)⟩
  · intro bad
    cases val : AtomicAccess.validate op (a.target false) with
    | none => rfl
    | some c =>
      obtain ⟨recEq,_,kind,shared⟩ := AtomicAccess.checked_iff.mp val
      have viewEq : a.slots false = c.record := Option.some.inj recEq
      rw [← viewEq] at kind
      change op.accepts a.element = true at kind
      rw [use] at kind
      rcases bad with ⟨n,m⟩|⟨w,s⟩
      · exact False.elim ((of_decide_eq_true kind).elim n m)
      · exact Bool.noConfusion (s.symm.trans (shared w))

end JsProof.Test262.AtomicWaitReceiver
