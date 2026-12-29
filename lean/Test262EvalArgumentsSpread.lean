import IteratorSpread
import Test262EvalResultInner
import Test262CallOrder

/-!
A pristine iterator factory returns a fresh next method. Each next executes the post-increment before checking the old index. The remaining suffix represents elements.slice(i). A terminal done record carries undefined and the value operation is unreachable on that record. The generic Spread rules derive the exact number of next and value operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalArguments
open Values (Text Datum Number)
open Objects (ObjectId Heap)
open Objects.CallSequence (Argument Action single collect Collected)
open GeneratorMeta (V unpack repack ascii num)
open EvalResult (Engine Completion Site perform Performs perform_iff)

open Spread (Receipt Ops Record Visits Expands)
def text (s : Text) : V := .primitive (.text s)

structure Cursor where
  rest : List Text
  calls : Nat
  reads : Nat

def advance : Cursor → Option Text × Cursor
  | ⟨[],i,j⟩ => (none,⟨[],i+1,j⟩)
  | ⟨x::xs,i,j⟩ => (some x,⟨xs,i+1,j⟩)

abbrev ResultOf := Receipt Cursor Unit V
def cursorOps : Ops Cursor Unit Unit Unit (Option Text) V where
  method s := (.ok (),s)
  iterator s _ := (.ok (),s)
  capture s _ := (.ok (),s)
  advance s _ _ :=
    let (x,t) := advance s
    (.ok x,t)
  done s r := (.ok r.isNone,s)
  value s x := match x with
    | none => (.error (),s)
    | some a => (.ok (text a),{s with reads := s.reads+1})

def endAt (xs : List Text) (i j : Nat) : ResultOf :=
  ⟨.exhausted,⟨[],i + xs.length + 1,j + xs.length⟩,xs.map text⟩

def iterator : Record Unit Unit := ⟨(),()⟩

theorem walked (xs : List Text) (i j : Nat) :
    Visits cursorOps iterator ⟨xs,i,j⟩ (endAt xs i j) := by
  induction xs generalizing i j with
  | nil => exact .stop rfl
  | cons x xs ih =>
    have eq : endAt (x::xs) i j = (endAt xs (i+1) (j+1)).prepend (text x) := by
      unfold endAt
      rw [List.length_cons, Nat.succ_add i xs.length, Nat.succ_add j xs.length]
      rfl
    rw [eq]
    exact .item rfl (ih (i+1) (j+1))

theorem expanded (xs : List Text) (i j : Nat) :
    Expands cursorOps ⟨xs,i,j⟩ (endAt xs i j) := .ready rfl (walked xs i j)

theorem full (xs : List Text) (i j : Nat) :
    Spread.expand cursorOps ⟨xs,i,j⟩ (xs.length+1) = some (endAt xs i j) := by
  apply (expanded xs i j).run
  change (xs.map text).length < xs.length+1
  rw [List.length_map]
  exact Nat.lt_succ_self _

theorem exact_counts {xs : List Text} {i j : Nat} {out : ResultOf}
    (steps : Expands cursorOps ⟨xs,i,j⟩ out) :
    out.items = xs.map text ∧ out.state.calls = i + xs.length + 1 ∧
    out.state.reads = j + xs.length ∧ out.exit = .exhausted := by
  rw [steps.deterministic (expanded xs i j)]
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.EvalArguments
