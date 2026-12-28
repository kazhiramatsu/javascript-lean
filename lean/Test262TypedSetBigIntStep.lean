import Test262TypedSetBigIntMachine

/-!
Abrupt completion of conversion on element zero preserves the receiver
byte history. A SyntaxError carries the newly allocated exception identity.
The ordinary branch exposes every successful indexed assertion.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetBigInt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)

open Assign (lengthKey indexKey)

open TypedSetGate (Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetStore (Edit Edits image Hooks Concrete Representative)
open TypedStaticStore (record)
open TypedSetGate (isBig)
open TypedSetGate.Read (create literal endOf)

open TypedSetPrimitive (State Memory)
open TypedColumn (lane)

def syntaxObject : Object := {prototype:=some 6}

def Answer.accepts (n : Nat) (old : Edits) (z : End State) : Answer → Bool
  | .values xs => decide (z.phase = .result ∧ z.status = .normal ∧
      z.heap.extra.data.syntaxError = none ∧ image (initialCells n) z.heap.extra.edits = xs)
  | .typeError => decide (z.phase = .put 0 ∧ z.status = .typeError ∧
      z.heap.extra.data.syntaxError = none ∧ z.heap.extra.edits = old)
  | .syntaxError => decide (z.phase = .put 0 ∧ z.status = .thrown (.object 8) ∧
      z.heap.extra.data.syntaxError = some 8 ∧ z.heap.node 8 = some syntaxObject ∧
      z.heap.extra.edits = old)

def advance (e : Element) (n : Nat) (old : Edits) : Command → Option Edits
  | .power => if 0 < n then some old else none
  | .set xs want => do
    guard (decide (xs.length ≤ 10))
    let z ← run e n xs old
    guard (want.accepts n old z)
    return z.heap.extra.edits

def Command.items (approx : Number) : Command → List V
  | .set xs _ => xs
  | .power => numSource approx

def Command.answer : Command → Answer
  | .set _ want => want
  | .power => .typeError

inductive Answer.Holds (n : Nat) (old : Edits) (z : End State) : Answer → Prop where
  | values : z.phase = .result → z.status = .normal → z.heap.extra.data.syntaxError = none →
      image (initialCells n) z.heap.extra.edits = xs → Holds n old z (.values xs)
  | typeError : z.phase = .put 0 → z.status = .typeError → z.heap.extra.data.syntaxError = none →
      z.heap.extra.edits = old → Holds n old z .typeError
  | syntaxError : z.phase = .put 0 → z.status = .thrown (.object 8) →
      z.heap.extra.data.syntaxError = some 8 → z.heap.node 8 = some syntaxObject →
      z.heap.extra.edits = old → Holds n old z .syntaxError

structure Completed (e : Element) (n : Nat) (old : Edits) (cmd : Command) (after : Edits)
    (approx : Number) (z : End State) : Prop where
  sourceOK : Arrays.literal (some 0) ((cmd.items approx).map some) = some (source (cmd.items approx))
  fresh : (start (cmd.items approx) old).node 8 = none
  trace : Runs context (ops e n) (start (cmd.items approx) old) .start z
  post : cmd.answer.Holds n old z
  writes : z.heap.extra.edits = after

variable {n : Nat} {e : Element} {old after : Edits} {cmd : Command}
  {z : End State} {a : Answer}

theorem Answer.holds (ok : a.accepts n old z = true) : a.Holds n old z := by
  cases a with
  | values =>
    obtain ⟨p,s,r,x⟩ := of_decide_eq_true ok
    exact .values p s r x
  | typeError =>
    obtain ⟨p,s,r,x⟩ := of_decide_eq_true ok
    exact .typeError p s r x
  | syntaxError =>
    obtain ⟨p,s,r,o,x⟩ := of_decide_eq_true ok
    exact .syntaxError p s r o x

theorem source_literal {xs : List V} (small : xs.length ≤ 10) :
    Arrays.literal (some 0) (xs.map some) = some (source xs) := by
  rw [Arrays.literal,List.length_map,ite_eq_left (Nat.le_trans small (by decide))];rfl

theorem advanced (ok : advance e n old cmd = some after) (x : Number) :
    ∃ z, Completed e n old cmd after x z := by
  cases cmd with
  | power =>
    by_cases positive : 0 < n
    · rw [advance,ite_eq_left positive] at ok
      cases ok
      exact ⟨_,rfl,rfl,number_rejected e n positive x old,.typeError rfl rfl rfl rfl,rfl⟩
    rw [advance,ite_eq_right positive] at ok
    cases ok
  | set xs expected =>
    rw [advance] at ok
    obtain ⟨_,size,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨z,done,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,wanted,endState⟩ := Assign.bind_some_iff.mp rest
    cases endState
    exact ⟨z,source_literal (of_decide_eq_true (guarded size)),rfl,
      TypedArrays.Transfer.sound (n:=32) done,Answer.holds (guarded wanted),rfl⟩

theorem Completed.unchanged {x : Number} (ran : Completed e n old cmd after x z)
    (failed : cmd.answer = .typeError ∨ cmd.answer = .syntaxError) : after = old := by
  rw [← ran.writes]
  generalize want : cmd.answer = answer at failed
  have ok := ran.post
  rw [want] at ok
  cases ok with
  | typeError _ _ _ same | syntaxError _ _ _ _ same => exact same
  | values => rcases failed with h | h <;> cases h
end JsProof.Test262.TypedSetBigInt
