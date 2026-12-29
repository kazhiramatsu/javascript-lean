import Test262AtomicRetry
import Test262AtomicBatchSort
import ObjectStringSeriesUnits

/-!
Synchronous batch clients. The labels generated from the loop index use exact Number addition and one UTF-16 unit. Worker indices are zero-based. Agent signifiers in the queue start at one, reserving zero for the parent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicBatch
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

open AtomicRetry (Notice Arg)

open AtomicRetry (Cells)
open Objects.Strings.Series (Sum Singleton addition single)

inductive Kind where
  | labels (explicit : Bool)
  | common
  | nan (big : Bool)
  | mixed
  deriving Repr, DecidableEq, Lean.ToExpr

def Kind.agents : Kind → List Nat
  | .labels _ => [0,1,2,3]
  | .common => [0,1,2]
  | .nan _ => [0]
  | .mixed => [0,1]

def Kind.view : Kind → View
  | .labels _ => .short
  | .nan true => .words
  | _ => .cells

def Kind.running : Kind → Nat
  | .labels _ => 0
  | _ => 1

def Kind.location : Kind → Nat
  | .labels _ => 1
  | _ => 0

def Kind.key (k : Kind) := k.location * k.view.format.width

def Kind.count : Kind → Arg
  | .labels true => .undef
  | .mixed => .nat 2
  | _ => .omitted

def Kind.notice (k : Kind) : Notice := ⟨.nat k.location,k.count⟩

def Kind.timeout : Kind → Nat → Option Datum
  | .nan _,_ => some (.number .nan)
  | .mixed,0 => some .undef
  | _,_ => none

def Kind.sorts : Kind → Bool
  | .labels _ | .mixed => true
  | _ => false

def Kind.span (k : Kind) (little : Bool) : Cells k.view Nat where
  word := fun _ => k.view.layout.fixed.span little k.location
  count := k.view.layout.fixed.span little k.running
  width := by cases k <;> first | rfl | rename_i b; cases b <;> rfl
  aligned := by intro _; cases k <;> first | rfl | rename_i b; cases b <;> rfl
  separate := by
    intro _
    cases k with
    | labels => exact (AtomicAgent.separate .short little).1
    | common | mixed => exact (AtomicAgent.separate .cells little).2
    | nan big => cases big <;> exact (AtomicAgent.separate _ little).2

theorem bounded (k : Kind) : 0 < k.agents.length ∧ k.agents.length ≤ 4 := by
  cases k <;> simp only [Kind.agents] <;> decide

theorem present {k : Kind} (inside : i ∈ k.agents) : i < 4 := by
  have valid : k.agents.all (fun i => i < 4) = true := by cases k <;> rfl
  exact of_decide_eq_true ((Values.checked_all _ _).mp valid i inside)

theorem charCode {k : Kind} (inside : i ∈ k.agents) : Sum 65 i ∧ Singleton (65+i) := by
  have lt := Nat.add_lt_add_left (present inside) 65
  exact ⟨addition (Nat.le_trans (Nat.le_of_lt lt) (by decide)),
    single (Nat.lt_of_lt_of_le lt (by decide))⟩

def label (k : Kind) (id : Nat) : Text :=
  match k with
  | .nan _ => []
  | .common => [65,32]
  | .labels _ | .mixed => [65+id,32]

def message (k : Kind) (id : Nat) := label k id ++ ascii "ok"

def expected (k : Kind) := k.agents.map (message k)

end JsProof.Test262.AtomicBatch
