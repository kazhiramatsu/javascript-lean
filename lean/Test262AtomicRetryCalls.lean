import Test262AtomicRetryMemory

/-!
Resolve actual JavaScript call forms through ToNumber and ValidateAtomicAccess. Distinguish explicit undefined from an omitted index, an omitted count from one, and both admitted infinite timeouts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRetry
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AsyncAtomicPair (Agent)
open AtomicWaitGate (Layout)

open AsyncAtomicLocation (offset point position)
open AtomicStoreViews (toNumber)

def Mode.layout : Mode → Layout
  | .shared => View.cells.layout
  | .split v => AsyncAtomicLocation.layout v

def Mode.running : Mode → Nat
  | .shared => 1
  | .split _ => 4

def Mode.index : Mode → Agent → Nat
  | .shared,_ => 0
  | .split _,x => position x

def Mode.span (m : Mode) (little : Bool) : Cells m.view Agent where
  word := fun x => m.layout.fixed.span little (m.index x)
  count := m.layout.fixed.span little m.running
  width := by
    cases m with
    | shared => rfl
    | split v => cases v <;> rfl
  aligned := by
    intro x
    cases m with
    | shared => rfl
    | split v => cases v <;> rfl
  separate := by
    intro x
    cases m with
    | shared => exact (AtomicAgent.separate .cells little).2
    | split v => exact (AsyncAtomicLocation.cell v little x).2.2.2.1

def location (l : Layout) (i : Nat) : AtomicAccess.Location :=
  ⟨l.fixed.record,i,i * (AtomicImmediate.fmt l).width⟩

def Mode.delay : Mode → Option Datum
  | .shared => none
  | .split _ => some (.number .posInfinity)

def delay (arg : Option Datum) : Option AtomicImmediate.Delay :=
  (toNumber (arg.getD .undef)).map AtomicImmediate.clamp

theorem paired (m : Mode) (little : Bool) (x : Agent) :
    (m.span little).count.start = (location m.layout m.running).offset ∧
    ((m.span little).word x).start = m.key x ∧
    (location m.layout (m.index x)).offset = m.key x ∧
    AtomicAccess.access .wait m.layout.target (AtomicViews.indexOf (.ofNat (m.index x))) () =
      (.ok (location m.layout (m.index x)),()) ∧
    AtomicAccess.access .add m.layout.target (AtomicViews.indexOf (.ofNat m.running)) () =
      (.ok (location m.layout m.running),()) ∧
    AtomicAccess.access .load m.layout.target (AtomicViews.indexOf (.ofNat m.running)) () =
      (.ok (location m.layout m.running),()) := by
  cases m with
  | shared => cases x <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | split v => cases v <;> cases x <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unbounded (m : Mode) :
    delay m.delay = some .infinity ∧
    AtomicCell.integer m.view.format (m.view.word 0) = some 0 ∧
    AtomicImmediate.choose (AtomicImmediate.compared m.layout 0)
      (inspected m.layout 0).reply.result .infinity = none ∧
    m.view.format.box (inspected m.view.layout 2).reply.result =
      .primitive (AsyncAtomicPair.expected m.view) := by
  cases m with
  | shared => exact ⟨rfl,rfl,rfl,rfl⟩
  | split v => cases v <;> exact ⟨rfl,rfl,rfl,rfl⟩

inductive Arg where
  | omitted
  | undef
  | nat (n : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

def Arg.input : Arg → Datum
  | .omitted | .undef => .undef
  | .nat n => .number (.ofNat n)

def Arg.count : Arg → Count
  | .omitted | .undef => .unlimited
  | .nat n => AtomicNotify.normalize (.ofNat n)

structure Notice where
  index : Arg
  count : Arg
  deriving Repr, DecidableEq, Lean.ToExpr

def Notice.check (l : Layout) (req : Notice) : Option (Nat × Count) := do
  let n ← toNumber req.index.input
  let (.ok loc,()) := AtomicAccess.access .notify l.target (AtomicViews.indexOf n) ()
    | none
  pure (loc.offset,req.count.count)

def Mode.args : Mode → Nat → Notice
  | .shared,0 => ⟨.undef,.nat 1⟩
  | .shared,_+1 => ⟨.omitted,.omitted⟩
  | .split _,0 => ⟨.nat 2,.omitted⟩
  | .split _,_+1 => ⟨.nat 0,.omitted⟩

theorem requested_byte (m : Mode) (i : Nat) :
    (m.args i).check m.layout = some (m.call i) := by
  cases m with
  | shared => cases i <;> rfl
  | split v => cases v <;> cases i <;> rfl

theorem probes (v : View) :
    (Notice.mk (.nat 1) .omitted).check (.split v : Mode).layout =
      some (offset v 1,.unlimited) ∧
    (Notice.mk (.nat 3) .omitted).check (.split v : Mode).layout =
      some (offset v 3,.unlimited) ∧
    (∀ x, offset v 1 ≠ Mode.key (.split v) x) ∧ (∀ x, offset v 3 ≠ Mode.key (.split v) x) := by
  cases v <;> exact ⟨rfl,rfl,by intro x; cases x <;> decide,by intro x; cases x <;> decide⟩

end JsProof.Test262.AtomicRetry
