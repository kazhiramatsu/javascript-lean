import Test262SmTypedFixedRead
import Test262SmSuperSpreadExplicit

/-!
Derived construction collects the actual argument and spreads it into super, then reads the branded buffer and detaches it. Transfer deletes all visible indices even when the requested length was nonzero. Integrity checks hold at either byte order and for all byte contents.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedFixed
open Objects
open Objects.Integrity (Ops Level Mutation Task close ordinary)
open Objects.Properties (Fields)
open TypedArrays (Witness Capacity)
open TypedArrays.Extensibility (Backing)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView defineIndexed)
open Assign (indexKey)
open Values (Number Text)
open GeneratorMeta (key str num flag V)

open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open SmClassEnvironments (throws)
open SmSuperSpread (number dots)
open SmTypedLoop (Visits Completed drain Literal)
open SmTypedHook (layout bytesOf width)
open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open TypedArrayStates (targetId bufferId)

open SmSuperSpread (Bound Spread initial)
open Objects.DataViews (Bytes)

def capacity (d : Bool) (n : Nat) := if d then Capacity.detached else .live (bytesOf n)
def snap (d : Bool) (n : Nat) (little : Bool) (bytes : Bytes) : Snapshot :=
  ⟨(layout n).record (capacity d n),little,bytes⟩
def backing : Backing := ⟨true,false⟩
def visible (d : Bool) (n : Nat) := if d then 0 else n

def startOK (d : Bool) (n : Nat) :=
  decide (n ≤ 4096) && (!d || decide (drain [num n] = some ()))

def Rest (n : Nat) := ∃ i h u, Bound true initial [num n] [num n] i h ∧ Spread h i 1 [num n] u

theorem rest_iff {n} : Literal [num n] ↔ Rest n := by
  constructor
  · rintro ⟨i,h,u,b,s⟩; exact ⟨i,h,u,.rest b,s⟩
  · rintro ⟨i,h,u,b,s⟩; cases b with
    | rest a => exact ⟨i,h,u,a,s⟩

structure Created (d : Bool) (n : Nat) : Prop where
  bounded : n ≤ 4096
  rest : d = true → Rest n
  build : SmTypedHook.Begun n
  drop : d = true → SmTypedHook.captured n ∧ TypedArraySetup.Detached (layout n) (bytesOf n)
  length : ∀ little bytes, count (snap d n little bytes) = visible d n
  fixed : ∀ little bytes, Fixed (snap d n little bytes) backing

theorem start_iff {n d} : startOK d n = true ↔ Created d n := by
  rw [startOK,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,decide_eq_true_eq,
    SmTypedLoop.drain_iff,rest_iff]
  constructor
  · rintro ⟨small,rs⟩
    have made := SmTypedHook.begun small
    refine ⟨small,?_,made,fun _ => ⟨SmTypedHook.buffer _,TypedArraySetup.detach _ _⟩,
      ?_,fun _ _ => rfl⟩
    · intro detached
      cases rs with
      | inr ok => exact ok
      | inl bad => cases detached; cases bad
    · intro little bytes
      cases d with
      | true => rfl
      | false =>
        change (width n (.live (bytesOf n))).getD 0 = n
        rw [made.2]; rfl
  · intro c
    refine ⟨c.bounded,?_⟩
    cases d with
    | false => exact .inl rfl
    | true => exact .inr (c.rest rfl)

-- No other expression holds a reference to the block's local view.
-- Separate its ordinary fields from the byte and argument projections.
def localView (p : Option Nat) : Objects.Object := {prototype := p}
def allocated (p : Option Nat) : Heap Unit := (Heap.allocate ⟨List.replicate targetId {},()⟩ (localView p)).2

theorem local_node (p : Option Nat) : (allocated p).node targetId = some (localView p) := by
  let h : Heap Unit := ⟨List.replicate targetId {},()⟩
  have found := h.node_allocate (localView p)
  have pos : (h.allocate (localView p)).1 = targetId := List.length_replicate
  rw [pos] at found
  exact found

def changed (p : Option Nat) := (allocated p).setNode targetId (close (localView p))

theorem changed_exact (ok : Created d n) (m : Mutation) (little bytes) (p) (t : Heap Unit) :
    Final (snap d n little bytes) backing m (allocated p) t ↔ t = changed p :=
  final_iff (local_node p) rfl (ok.fixed little bytes) m t

end JsProof.Test262.SmTypedFixed
