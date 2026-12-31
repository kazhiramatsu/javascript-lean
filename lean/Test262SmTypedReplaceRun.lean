import Test262SmTypedReplaceRead
import Test262SmTypedReplaceMessage

/-!
ECMA-262 2025 §23.2.3.36. The first argument may have any Number value. Throwing during conversion pre-empts even invalid indices. When valueOf detaches and returns, every index fails revalidation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedReplace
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

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrays.Ranges (Ops)

open SmTypedLoop (Literal drain Visits Completed)
open SmTypedHook (Timing ops start last value)
open TryCatch (World)


open TypedArrays

def entrypoint : TypedArrayBrands.Entry := ⟨33,.prototype,"with",2,.validate⟩
def emit (x : Operand) := Value.primitive (.number x.read)

structure Interrupted (n : Nat) (x : Number) (h t : World) : Prop where
  messageReady : ∀ s : Text, Text.Representable (message s) → Padded s
  lookup : SmTypedHook.Lookup n entrypoint [.primitive (.number x),argument]
  callback : Thrown h t
  ordered : Replacement.Checked (failure n) h (.primitive (.number x)) argument
    (.throwValue (.object h.nodes.length),t)
  harness : Caught h t

theorem interrupted {n h} (live : SmTypedHook.Begun n) (ok : Stable h) (x : Number) :
    Interrupted n x h (added h) := by
  have fail := thrown ok
  exact ⟨padded,SmTypedHook.linked live rfl rfl _,fail,
    Replacement.value_threw (n:=n) (t:=h) (x:=x) live.2 rfl fail.scalar,caught ok⟩

theorem interrupted_all {n h} (live : SmTypedHook.Begun n) (ok : Stable h)
    (xs : List Operand) :
    ∃ t, Visits (fun a => Interrupted n a.read) xs h t ∧ Stable t := by
  induction xs generalizing h with
  | nil => exact ⟨_,.done,ok⟩
  | cons x xs ih =>
    obtain ⟨t,steps,good⟩ := ih ok.after
    exact ⟨t,.more (interrupted live ok x.read) steps,good⟩

theorem count_early {n xs h t}
    (ok : Visits (fun a : Operand => Interrupted n a.read) xs h t) :
    t.nodes.length = h.nodes.length + xs.length := by
  induction ok with
  | done => rfl
  | more step _ ih =>
    rw [ih,step.callback.exactHeap]
    simp only [added,Heap.allocate,List.length_append,List.length_cons,
      List.length_nil,Nat.add_assoc,Nat.add_comm 1]

theorem lost (n : Nat) (off : ArraySearch.Offset) : Relative.within n off 0 = none := by
  cases test : Relative.within n off 0 with
  | none => rfl
  | some k => exact False.elim (Nat.not_lt_zero _ (Relative.within_iff.mp test).2)

structure Rejected (n v : Nat) (x : Number) (h t : World) : Prop where
  lookup : SmTypedHook.Lookup n entrypoint [.primitive (.number x),value]
  change : SmTypedHook.Detached n .late v
  ordered : Replacement.Checked (ops n .late v) (start n .late) (.primitive (.number x)) value
    (.normal .range,last .late)
  harness : Checked .range h t

theorem rejected {n h} (small : n ≤ 4096) (ready : Ready h) (v : Nat) (x : Number) :
    Rejected n v x h (next .range h) := by
  have cb := SmTypedHook.detached small .late v
  refine ⟨SmTypedHook.linked cb.constructed rfl rfl _,cb,?_,ready.checked _⟩
  refine (Replacement.current (n:=n) (x:=x) (t:=start n .late)
    cb.constructed.2 rfl cb.converted).mpr ?_
  rw [cb.bounds]
  exact .rejected (lost n _)

theorem rejected_all {n h} (small : n ≤ 4096) (ready : Ready h) (v : Nat)
    (xs : List Operand) :
    ∃ t, Visits (fun a => Rejected n v a.read) xs h t ∧ Ready t := by
  induction xs generalizing h with
  | nil => exact ⟨_,.done,ready⟩
  | cons x xs ih =>
    obtain ⟨t,steps,after⟩ := ih (ready.after .range)
    exact ⟨t,.more (rejected small ready v x.read) steps,after⟩

theorem count_late {n v xs h t}
    (ok : Visits (fun a : Operand => Rejected n v a.read) xs h t) :
    t.nodes.length = h.nodes.length + xs.length := by
  induction ok with
  | done => rfl
  | more step _ ih =>
    rw [ih,step.harness.effects.1,List.length_cons,Nat.add_assoc,Nat.add_comm 1]

end JsProof.Test262.SmTypedReplace
