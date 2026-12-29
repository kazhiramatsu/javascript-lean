import Test262AtomicTimeoutSchedule
import Test262Reflexivity

/-!
Int32 views with disjoint readiness and waiting cells. Registration and reporting order are independent of the ready counter. Deadlines are finite and no clock-speed assumption implies registration before a notify.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicTimeout
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (admit resume2023 syncTail2025 notified timed)
open AtomicBatch (held called)

open AtomicRetry (Ready Weave Joint Clear)

inductive Kind where
  | negative | nan | zero | one | two
  deriving Repr, DecidableEq, Lean.ToExpr

def Kind.layout : Kind → AtomicBatch.Kind
  | .negative | .nan => .nan false
  | .zero | .one | .two => .common

def Kind.ids (k : Kind) := k.layout.agents

def Kind.amount : Kind → Nat
  | .one => 1
  | .two => 2
  | _ => 0

def Kind.arg : Kind → Number
  | .negative => .ofInt (-1)
  | .nan => .nan
  | k => .ofNat k.amount

def Kind.count (k : Kind) := AtomicNotify.normalize k.arg

def Kind.sorted (k : Kind) := decide (0 < k.amount)

def Kind.sleeps (k : Kind) := decide (k ≠ .negative)

theorem Kind.normalized (k : Kind) : k.count = .finite k.amount := by
  cases k <;> kernel_rfl

theorem Kind.bounds (k : Kind) : k.amount < k.ids.length ∧ k.ids.length ≤ 3 := by
  cases k <;> decide

theorem Kind.unique (k : Kind) : Unique k.ids := by
  have one : Unique [0] := .cons (by intro h; cases h) .nil
  have absent : 0 ∉ ([1,2] : List Nat) := by
    intro h
    cases h with
    | tail _ h => cases h with
      | tail _ h => cases h
  have other : 1 ∉ ([2] : List Nat) := by
    intro h
    cases h with
    | tail _ h => cases h
  have three : Unique [0,1,2] := .cons absent (.cons other (.cons (by intro h; cases h) .nil))
  cases k with
  | negative | nan => exact one
  | zero | one | two => exact three

theorem clamp_long :
    AtomicRetry.delay (some (.number (.ofNat 1000))) = some (.positive (.ofNat 1000)) ∧
    NumberText.render (.ofNat 1000) = some (ascii "1000") := by
  constructor <;> kernel_rfl

theorem Kind.addresses (k : Kind) (little : Bool) (i : Nat) :
    ((k.layout.span little).word i).start = 0 ∧
    (k.layout.span little).count.start = 4 ∧
    AtomicAccess.access .add k.layout.view.layout.target (AtomicViews.indexOf (.ofNat 1)) () =
      (.ok (AtomicRetry.location k.layout.view.layout 1),()) ∧
    AtomicAccess.access .load k.layout.view.layout.target (AtomicViews.indexOf (.ofNat 1)) () =
      (.ok (AtomicRetry.location k.layout.view.layout 1),()) ∧
    AtomicAccess.access .wait k.layout.view.layout.target (AtomicViews.indexOf (.ofNat 0)) () =
      (.ok (AtomicRetry.location k.layout.view.layout 0),()) ∧
    AtomicAccess.access .notify k.layout.view.layout.target (AtomicViews.indexOf (.ofNat 0)) () =
      (.ok (AtomicRetry.location k.layout.view.layout 0),()) ∧
    AtomicCell.integer k.layout.view.format (k.layout.view.word 0) = some 0 := by
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {k : Kind}

theorem memory (ok : Admitted k.ids k.count m) (little : Bool)
    (ready : Ready k.layout.view k.ids.length 0 rs)
    (weave : Weave (m.early ++ m.late) rs actions) :
    ∃ t, Joint (k.layout.span little) actions zeros t ∧
      Clear (k.layout.span little) t ∧ (k.layout.span little).count.read t = k.ids.length := by
  have order : AtomicBatch.Schedule k.layout m.early m.late := ok.visits
  obtain ⟨t,run,clean,endState⟩ := AtomicBatch.physical k.layout little order ready weave
  rw [order.amount] at endState
  exact ⟨_,run,clean,endState⟩

theorem possible (ok : Admitted k.ids k.count m) (little : Bool) :
    ∃ rs actions t, Ready k.layout.view k.ids.length 0 rs ∧
      Weave (m.early ++ m.late) rs actions ∧
      Joint (k.layout.span little) actions zeros t ∧
      Clear (k.layout.span little) t ∧ (k.layout.span little).count.read t = k.ids.length :=
  AtomicBatch.possible little (k := k.layout) (early := m.early) (late := m.late) ok.visits

theorem enough (k : Kind) (m : Schedule) :
    hits k.count m.active = k.amount ↔ k.amount ≤ m.active.length := by
  rw [k.normalized,hits,Count.used]
  constructor
  · intro eq
    exact eq ▸ Nat.min_le_right k.amount m.active.length
  · exact Nat.min_eq_left

theorem Interval.late (ids : List Nat) : Interval [] ids [] ids := by
  induction ids with
  | nil => exact .idle
  | cons i ids ih => exact .arrive (.expire (left := []) (fun h => by cases h) ih)

def Kind.full (k : Kind) : Schedule :=
  ⟨k.ids,[],k.ids,[],rest k.count k.ids⟩

def Kind.missed (k : Kind) : Schedule := ⟨[],[],[],k.ids,k.ids⟩

def Kind.already (k : Kind) : Schedule := ⟨k.ids,k.ids,[],[],[]⟩

theorem full (k : Kind) : Admitted k.ids k.count k.full :=
  ⟨k.unique,by change (k.ids ++ []).Perm k.ids; rw [List.append_nil],
    Interval.register [] _,Interval.empty _⟩

theorem missed (k : Kind) : Admitted k.ids k.count k.missed :=
  ⟨k.unique,.refl _,.idle,by cases k <;> exact Interval.late _⟩

theorem already (k : Kind) : Admitted k.ids k.count k.already :=
  ⟨k.unique,by change (k.ids ++ []).Perm k.ids; rw [List.append_nil],Interval.late _,by cases k <;> exact .idle⟩

end JsProof.Test262.AtomicTimeout
