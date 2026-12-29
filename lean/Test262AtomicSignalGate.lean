import Test262AtomicSignalQueue
import Test262AsyncAtomicWokenClock

/-!
The private capability probe must observe a mismatching expected word. In each shared worker the wait index is converted independently from the explicit notify index. A finite positive delay and a matching zero word take the blocking branch on a worker permitted to block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicSignal
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AtomicWaitGate (Layout)

open AtomicAgent (Merge Ordered Together Limit Notice)
open AsyncAtomicWake (Sample Clock Measured)
open AsyncAtomicWoken (under timely)
open AsyncAtomicNotify (notifiedText)

inductive Style where
  | renotify | absent | elapsed
  deriving DecidableEq, Lean.ToExpr, Repr

def Style.measures (kind : Style) := decide (kind = .elapsed)

def Style.delay (kind : Style) : Nat := if kind.measures then 10000 else 1000

def Style.key : Style → AtomicImmediate.Atom
  | .absent => .noneGiven
  | _ => .zero

def request (kind : Style) : AtomicAccess.Request Unit := fun s =>
  (AtomicAccess.numberIndex (kind.key.num.getD .nan),s)

theorem key_zero (kind : Style) :
    kind.key.num = some (if kind = .absent then .nan else .posZero) ∧
    request kind () = (.ok 0,()) := by cases kind <;> exact ⟨rfl,rfl⟩

structure Ready (v : View) (kind : Style) : Prop where
  safe :
    let l : Layout := ⟨v.layout.big,true,1⟩
    AtomicAccess.access .wait l.target AtomicCell.firstIndex () = (.ok ⟨l.fixed.record,0,0⟩,()) ∧
    AtomicImmediate.choose (AtomicImmediate.compared l 1)
      (inspected l 0).reply.result .infinity = some .mismatch
  index : AtomicAccess.access .wait v.layout.target (request kind) () =
    (.ok ⟨v.layout.fixed.record,0,0⟩,())
  notified : AtomicAccess.access .notify v.layout.target AtomicCell.firstIndex () =
    (.ok ⟨v.layout.fixed.record,0,0⟩,())
  budget : AtomicImmediate.clamp (.ofNat kind.delay) = .positive (.ofNat kind.delay)
  expected : AtomicCell.integer v.format (v.word 0) = some 0
  blocking : AtomicImmediate.choose (AtomicImmediate.compared v.layout 0)
    (inspected v.layout 0).reply.result (.positive (.ofNat kind.delay)) = none
  ready : ∀ b, ((v.word (AtomicAgent.bit b)).value = (v.word 1).value ↔ b = true)

theorem gate (v : View) (kind : Style) : Ready v kind :=
  ⟨AtomicAgent.capability v.layout.big,by cases kind <;> cases v <;> rfl,
   (AtomicAgent.access v).2.2.2.2,by cases kind <;> rfl,
   (AsyncAtomicWoken.finite v).2.1,by cases kind <;> cases v <;> rfl,
   fun b => (AtomicAgent.compared v b).2⟩

structure Program where
  view : View
  style : Style
  initial : Notice
  status : Text
  again : Option Notice
  deriving Lean.ToExpr, Repr

def compatible (v : View) (k : Style) :=
  match k with
  | .absent => decide (v = View.cells)
  | .renotify => decide (v = View.short)
  | .elapsed => decide (v ≠ View.short)

def complete (p : Program) :=
  compatible p.view p.style && decide (p.initial.expected = 1 ∧ p.status = notifiedText) &&
    match p.style,p.again with
    | .elapsed,none => true
    | .absent,some n | .renotify,some n => decide (n.expected = 0)
    | _,_ => false

structure Checked (p : Program) : Prop where
  compatible : compatible p.view p.style = true
  initial : p.initial.expected = 1
  status : p.status = notifiedText
  again : match p.style,p.again with
    | .elapsed,none => True
    | .absent,some n | .renotify,some n => n.expected = 0
    | _,_ => False

theorem complete_iff : complete p = true ↔ Checked p := by
  rw [complete,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  have tail : (match p.style,p.again with
      | .elapsed,none => true
      | .absent,some n | .renotify,some n => decide (n.expected = 0)
      | _,_ => false) = true ↔
      (match p.style,p.again with
      | .elapsed,none => True
      | .absent,some n | .renotify,some n => n.expected = 0
      | _,_ => False) := by
    cases p.style <;> cases p.again <;> simp
  rw [tail]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩,
    fun h => ⟨⟨h.compatible,h.initial,h.status⟩,h.again⟩⟩

end JsProof.Test262.AtomicSignal
