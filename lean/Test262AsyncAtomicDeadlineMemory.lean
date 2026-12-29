import Test262AsyncAtomicNotify

/-!
ES2025 DoWait's read and Atomics.add are distinct seq-cst events. Notification does not re-test the changed word.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicDeadline
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

open AtomicNotify (Effect Waiter)
open AsyncAtomicImmediate (Work Ledger Job reserved arrayResult unitResult failedResult entry
  sequence Pending listen Ready During Collected collect shift Assertion Verified asserted
  asserted_iff ResultLog signal Delivered)

open AsyncAtomicNotify (WaitState Woken sleeper add signals notifiedText notifiedValue
  fulfilled deliver direct Single Prototypes Exposed Present allocate)

open AtomicCell (firstIndex)
open AtomicImmediate (clamp Delay choose)

def layout : Layout := ⟨false,true,8⟩

/-- Positive, integral binary64 timeout. The model permits every interleaving
of the same-agent timeout job after the initiating Script returns. -/
def admits (n : Nat) :=
  decide (n ≠ 0 ∧ n ≤ 2^53 ∧ clamp (.ofNat n) = Delay.positive (.ofNat n))

structure Finite (n : Nat) : Prop where
  positive : n ≠ 0
  bound : n ≤ 2^53
  converted : clamp (.ofNat n) = Delay.positive (.ofNat n)

theorem finite_iff : admits n = true ↔ Finite n := by
  constructor
  · intro ok
    obtain ⟨positive,bound,result⟩ := of_decide_eq_true ok
    exact ⟨positive,bound,result⟩
  · intro ok
    exact decide_eq_true ⟨ok.positive,ok.bound,ok.converted⟩

theorem Finite.waits (ok : Finite n) :
    (Number.ofNat n).finiteUnits = some (false,n*2^1074) ∧
    AtomicCell.integer (fmt layout) (.number 0) = some 0 ∧
    AtomicImmediate.compared layout 0 = (inspected layout 0).reply.result ∧
    choose (AtomicImmediate.compared layout 0) (inspected layout 0).reply.result
      (clamp (.ofNat n)) = none := by
  rw [ok.converted]
  exact ⟨Number.natural_exact ok.bound,rfl,rfl,rfl⟩

def increment : Record :=
  ⟨⟨.arithmetic false (.number 1),.discard⟩,0,⟨.modify,0,1⟩⟩

theorem access :
    AtomicAccess.access .waitAsync layout.target firstIndex () =
      (.ok ⟨layout.fixed.record,0,0⟩,()) ∧
    AtomicAccess.access .add layout.target firstIndex () =
      (.ok ⟨layout.fixed.record,0,0⟩,()) ∧
    AtomicAccess.access .notify layout.target firstIndex () =
      (.ok ⟨layout.fixed.record,0,0⟩,()) := ⟨rfl,rfl,rfl⟩

def written (little : Bool) := increment.commit (area layout little) zeros

theorem memory (little : Bool) :
    let a := area layout little
    let rs := [inspected layout 0,increment]
    Serial (fmt layout) a rs zeros (written little) ∧
      a.read (written little) = 1 ∧
      AtomicCell.events true (fmt layout) a rs =
        [⟨.seqCst,true,a,some 0,none⟩,⟨.seqCst,true,a,some 0,some 1⟩] := by
  have seen : (area layout little).read zeros = 0 :=
    Objects.DataViews.pack_zero (fun _ => rfl) _ _ _
  have valid : increment.Checked (fmt layout) := ⟨AtomicCell.transfer_iff.mp rfl,rfl⟩
  exact ⟨.cons seen ⟨.read,rfl⟩ (.cons seen valid .nil),
    Record.observes valid rfl seen,rfl⟩

theorem outside (little : Bool) (apart : (area layout little).Apart b) :
    b.read (written little) = b.read zeros :=
  (memory little).1.frame apart

end JsProof.Test262.AsyncAtomicDeadline
