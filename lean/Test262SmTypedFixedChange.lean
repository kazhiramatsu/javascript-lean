import Test262SmTypedFixedReject

/-!
On a fixed view without other keys, prevention, sealing and freezing produce the same closed object. A zero visible element count includes detached views. The operation's completion still distinguishes the three mutations and preserves any failure state.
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



variable {S : Type} {h : Heap S} {a : Snapshot} {b : Backing} {o : Objects.Object}

def count (a : Snapshot) := a.record.length.getD 0

theorem count_iff {n} : count a = n+1 ↔ a.record.length = some (n+1) := by
  unfold count
  cases a.record.length with
  | none => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | some k => exact ⟨fun h => congrArg some h,fun h => Option.some.inj h⟩

theorem noKeys (empty : count a = 0) (node : h.node a.record.id = some o)
    (bare : o.ownKeys = []) (b : Backing) :
    (ops a b).keys h a.record.id = some (.normal [],h) := by
  rw [enumerated node]
  unfold count at empty
  rw [TypedArrays.Keys.plan,empty,bare]
  rfl

theorem trivially (empty : count a = 0) (node : h.node a.record.id = some o)
    (bare : o.ownKeys = []) (fixed : Fixed a b) (level : Level) :
    let post := h.setNode a.record.id (close o)
    Mutation.run (ops a b) h a.record.id (.set level) =
      some (.normal (.object a.record.id),post) ∧
    ∀ check, Integrity.run (ops a b) post a.record.id (.check check) =
      some (.normal true,post) := by
  have ks := noKeys empty (Heap.node_setNode node (close o)) bare b
  obtain ⟨yes,no⟩ := closed node fixed
  constructor
  · rw [Mutation.run,Integrity.apply,Integrity.closed_first yes ks]
    rfl
  · intro check
    rw [check_after no ks]
    rfl

def fails (n : Nat) : Mutation → Bool
  | .prevent => false
  | .set _ => decide (0 < n)

def answer (a : Snapshot) (m : Mutation) : Objects.Completion Objects.Value :=
  if fails (count a) m then .typeError else .normal (.object a.record.id)

structure Final (a : Snapshot) (b : Backing) (m : Mutation) (h t : Heap S) : Prop where
  run : Mutation.run (ops a b) h a.record.id m = some (answer a m,t)
  prevent : (ops a b).prevent h a.record.id = some (.normal true,t)
  stopped : (ops a b).extensible t a.record.id = some (.normal false,t)
  test : ∀ check, Integrity.run (ops a b) t a.record.id (.check check) =
    some (.normal (decide (count a = 0)),t)
  frame : ∀ j, j ≠ a.record.id → t.node j = h.node j

theorem final_iff (node : h.node a.record.id = some o)
    (bare : o.ownKeys = []) (fixed : Fixed a b) (m : Mutation) (t : Heap S) :
    Final a b m h t ↔ t = h.setNode a.record.id (close o) := by
  obtain ⟨yes,no⟩ := closed node fixed
  constructor
  · intro ok
    have same := ok.prevent.symm.trans yes
    exact congrArg Prod.snd (Option.some.inj same)
  · rintro rfl
    refine ⟨?_,yes,no,?_,fun _ neq => Heap.node_setNode_other h neq _⟩
    · cases m with
      | prevent => rw [Mutation.run,yes];rfl
      | set level =>
        cases eq : count a with
        | zero =>
          rw [answer,eq]
          exact (trivially eq node bare fixed level).1
        | succ k =>
          rw [answer,eq]
          exact (refused_with_state (count_iff.mp eq) node fixed level).1
    · intro level
      cases eq : count a with
      | zero => exact (trivially eq node bare fixed level).2 _
      | succ _ => exact nonempty (count_iff.mp eq) (Heap.node_setNode node _) b _

end JsProof.Test262.SmTypedFixed
