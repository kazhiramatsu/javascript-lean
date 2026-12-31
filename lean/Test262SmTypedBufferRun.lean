import Test262SmTypedBufferRead

/-!
Every declaration owns a fixed-length buffer in its own slot projection. Resolve its binding anew for each constructor, derive exact offset, alignment, divisibility and end-of-buffer checks, and require that cap and detach count survive the attempt.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedBuffer
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open TypedCtorBuffer (Argument Call Claim Check Backing Observable Satisfied)
open TypedArrayStates (targetId bufferId)
open TypedArrays.Region (Fault Constructed run)
open SmClassMembers (same endCheck)
open SmIntrinsicError (Ready Checked next)
open TryCatch (World)
open Values (Number)

def Slot.back (s : Slot) : Backing := ⟨false,.bytes s.bytes,false⟩
def Slot.live (s : Slot) := TypedCtorBuffer.start .int32 s.back false
def Slot.small (s : Slot) := decide (s.bytes ≤ 65536)
structure Created (s : Slot) : Prop where
  bounded : s.bytes ≤ 65536
  index : DataViews.toIndex (.ofNat s.bytes) = .ok s.bytes
  made : BufferCopy.Made s.bytes bufferId .fixed none DataViews.zeros
  size : s.live.cap = .live s.bytes

theorem created_iff {s : Slot} : s.small = true ↔ Created s := by
  constructor
  · intro ok
    have size : s.bytes ≤ 65536 := of_decide_eq_true ok
    have small : s.bytes < 2^53 := Nat.lt_of_le_of_lt size (by decide)
    exact ⟨size,DataViews.index_natural (Nat.le_trans size (by decide)),
      .fixed (BufferCopy.allocate (Nat.le_refl _) small),rfl⟩
  · exact fun ok => decide_eq_true ok.bounded

def Bank.safe (b : Bank) := b.first.small && match b.other with
  | none => true
  | some s => s.small && decide (s.name ≠ b.first.name)

def Allocated (b : Bank) :=
  Created b.first ∧ ∀ s, b.other = some s → Created s ∧ s.name ≠ b.first.name

theorem allocation_iff {b : Bank} : b.safe = true ↔ Allocated b := by
  rw [Bank.safe,Bool.and_eq_true,created_iff,Allocated]
  cases b.other with
  | none =>
    exact ⟨fun ok => ⟨ok.1,fun _ h => by cases h⟩,fun ok => ⟨ok.1,rfl⟩⟩
  | some s =>
    constructor
    · intro ok
      obtain ⟨live,ne⟩ := Bool.and_eq_true_iff.mp ok.2
      refine ⟨ok.1,?_⟩
      intro x hit
      cases hit
      exact ⟨created_iff.mp live,of_decide_eq_true ne⟩
    · intro ok
      have extra := ok.2 s rfl
      exact ⟨ok.1,Bool.and_eq_true_iff.mpr ⟨created_iff.mpr extra.1,decide_eq_true extra.2⟩⟩

theorem selected {b : Bank} (ok : Allocated b) {name s} (found : b.resolve name = some s) :
    Created s ∧ s.name = name := by
  unfold Bank.resolve at found
  split at found
  · rename_i eq
    cases found
    exact ⟨ok.1,eq.symm⟩
  · obtain ⟨x,other,test⟩ := unpack found
    split at test
    · rename_i eq
      cases test
      exact ⟨(ok.2 _ other).1,eq⟩
    · cases test

abbrev Outcome := Except Fault TypedArrays.Witness

def check (s : Slot) (q : Step) :=
  let (o,t) := TypedArrays.Region.run (q.call.input .int32 s.back) targetId s.live
  decide (t.cap = TypedArrays.Capacity.live s.bytes ∧ t.detached = 0) && q.expect.claim.accepts o

structure One (s : Slot) (q : Step) (o : Outcome) : Prop where
  gate : TypedArrays.Entry.Enter (some (TypedArrayFamily.address .constructor .int32))
    (.object bufferId) (.ok (.input bufferId))
  cast : q.call.Converted .int32 s.back
  input : Constructed (q.call.input .int32 s.back) targetId s.live (o,s.live)
  observed : Satisfied .int32 s.live q.expect.claim o

theorem check_iff {s q} : check s q = true ↔ ∃ o, One s q o := by
  unfold check
  cases hit : TypedArrays.Region.run (q.call.input .int32 s.back) targetId s.live with
  | mk out t =>
    have built := TypedArrays.Region.run_iff.mp hit
    constructor
    · intro ok
      obtain ⟨kept,seen⟩ := Bool.and_eq_true_iff.mp ok
      have same : t.cap = TypedArrays.Capacity.live s.bytes ∧ t.detached = 0 := of_decide_eq_true kept
      have eq : t = s.live := by
        obtain ⟨c,x⟩ := t
        obtain ⟨live,zero⟩ := same
        change c = TypedArrays.Capacity.live s.bytes at live
        change x = 0 at zero
        cases live; cases zero; rfl
      cases eq
      exact ⟨_,.object,q.call.converted _ _,built,(TypedCtorBuffer.accepts_iff built).mp seen⟩
    · rintro ⟨_,ok⟩
      cases built.unique ok.input
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨rfl,rfl⟩,
        (TypedCtorBuffer.accepts_iff built).mpr ok.observed⟩

theorem unique {s q o v} (left : One s q o) (right : One s q v) : o = v :=
  congrArg Prod.fst (left.input.unique right.input)

theorem accepts_length {s q o n} (ok : One s q o) (size : q.expect = .size n) :
    ∃ w, o = .ok w ∧ w.length = some n ∧ Observable .int32 s.live w := by
  have seen := ok.observed
  rw [size] at seen
  cases o with
  | ok w => exact ⟨w,rfl,seen⟩
  | error => cases seen

theorem rejects_range {s q o} (ok : One s q o) (size : q.expect = .reject) :
    ∃ f, o = .error f ∧ f.error = .rangeError := by
  have seen := ok.observed
  rw [size] at seen
  cases o with
  | ok => cases seen
  | error f => exact ⟨f,rfl,seen⟩

end JsProof.Test262.SmTypedBuffer
