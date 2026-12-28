import Test262TypedCtorIndexInput
import Test262TypedCtorBufferRun

/-!
Recover the constructor execution from one shared ToIndex result.
The bound and alignment obligations still depend on the element width.
All three forms prove the actual inherited getter, ordinary constructor
read and prototype query. Primitive allocation permits both byte orders.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorIndex
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open TypedArrays.Region (Fault Constructed)
open DataViews (Error)
open TypedCtorNew (Size)

open TypedCtorBuffer (State Observable Call Claim Satisfied)
open TypedCtorNew (Source Made)
open TypedArrays.Entry (Enter)
open TypedArrayFamily (address)
open DataViews (toIndex)
set_option exponentiation.threshold 4096

def Backing.storage (b : Backing) : TypedCtorBuffer.Backing := ⟨b.shared,.bytes b.bytes,false⟩
def Backing.initial (b : Backing) : State := ⟨.live b.bytes,0⟩

def Path.fits (e : Element) (n : Nat) : Path → Bool
  | .count => decide (n ≤ 4096)
  | .explicit b => decide (n * e.bytes ≤ b.bytes)
  | .offset b => decide (n % e.bytes = 0 ∧ b.bytes % e.bytes = 0 ∧ n ≤ b.bytes)

def CallSite (e : Element) (b : Backing) (c : Call) (claim : Claim) :=
  Enter (some (address .constructor e)) (.object bufferId) (.ok (.input bufferId)) ∧
  ∃ w, Constructed (c.input e b.storage) targetId b.initial (.ok w,b.initial) ∧
    Satisfied e b.initial claim (.ok w)

def sized (n : Nat) (e : Element) :=
  ∀ le, ∃ mem, Made (.count n) e .passthrough le mem ∧
    TypedCtorNew.Holds (.count n) e .passthrough le mem (.shape n false none)

inductive Output (e : Element) (x : Number) (n : Nat) : Path → Prop where
  | count : Enter (some (address .constructor e)) (.number x) (.ok (.size n)) →
      sized n e → Output e x n .count
  | explicit : CallSite e b ⟨.number .posZero,.number x⟩ (.length n) →
      Output e x n (.explicit b)
  | offset : CallSite e b ⟨.number x,.missing⟩ (.offset (.ofNat n)) →
      Output e x n (.offset b)

theorem created {n : Nat} (bound : n ≤ 4096) (e : Element) : sized n e := by
  let x := Source.count n
  have good : x.valid e = true := by
    have len : (x.sample e).cells.length = n := x.length e
    change (((decide ((x.sample e).cells.length ≤ 4096) && true) && true) && true) = true
    rw [len,decide_eq_true bound]
    rfl
  intro le
  obtain ⟨mem,ready⟩ := TypedCtorNew.made (flags:=⟨true,true,false⟩) (f:=.passthrough)
    good (fun _ => rfl) (.head _) le
  refine ⟨mem,ready,TypedCtorNew.matchesPost ready ?_⟩
  change ((decide (n = n) && true) && true) = true
  rw [decide_eq_true (Eq.refl n)]
  rfl

theorem explicit_count {x : Number} {n : Nat} {b : Backing} {e : Element}
    (index : toIndex x = .ok n) (fits : n*e.bytes ≤ b.bytes) : Output e x n (.explicit b) := by
  let c : Call := ⟨.number .posZero,.number x⟩
  let w := (Layout.mk e 0 (some n)).record (.live b.bytes)
  have done : Constructed (c.input e b.storage) targetId b.initial (.ok w,b.initial) := by
    refine .aligned (start:=0) (t:=b.initial) rfl (Nat.zero_mod _) ?_
    refine .supplied (conv:=TypedCtorBuffer.Argument.coerce e (.number x)) (t:=b.initial)
      (n:=n) rfl (congrArg (fun y => (y,b.initial)) index) ?_
    exact .success rfl (.explicit ((Nat.zero_add (n * e.bytes)).symm ▸ fits))
  have valid := TypedArrays.live_iff.mp done.valid.bounded
  exact .explicit ⟨.object,w,done,TypedArrays.live_length valid,TypedCtorBuffer.observable done⟩

theorem offset_count {x : Number} {n : Nat} {b : Backing} {e : Element}
    (index : toIndex x = .ok n) (aligned : n % e.bytes = 0) (whole : b.bytes % e.bytes = 0)
    (fits : n ≤ b.bytes) : Output e x n (.offset b) := by
  let c : Call := ⟨.number x,.missing⟩
  let w := (Layout.mk e n (some ((b.bytes-n)/e.bytes))).record (.live b.bytes)
  have done : Constructed (c.input e b.storage) targetId b.initial (.ok w,b.initial) :=
    .aligned (start:=n) (t:=b.initial) (congrArg (fun y => (y,b.initial)) index) aligned
      (.omitted rfl (.success rfl (.implicit rfl whole fits)))
  have read : w.byteOffset = n := by rw [TypedArrays.Witness.byteOffset,done.valid.bounded];rfl
  exact .offset ⟨.object,w,done,congrArg Number.ofNat read,TypedCtorBuffer.observable done⟩

theorem observed {e : Element} {path : Path} {x : Number} {n : Nat}
    (index : toIndex x = .ok n) (fit : path.fits e n = true) : Output e x n path := by
  cases path with
  | count => exact .count (.size index) (created (of_decide_eq_true fit) e)
  | explicit => exact explicit_count index (of_decide_eq_true fit)
  | offset b =>
    rw [Path.fits,decide_eq_true_eq] at fit
    exact offset_count index fit.1 fit.2.1 fit.2.2
end JsProof.Test262.TypedCtorIndex
