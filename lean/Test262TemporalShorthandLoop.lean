import Test262TemporalShorthandRestore

/-!
Read the live props array on both passes. Updating Object.prototype
does not change the array's own data slots. The two loops share the
same array even after the Temporal method allocates its result.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShorthand
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Live Site MemberLookup Enters)
open TemporalPrecision (Pristine Bag Seen)
open TemporalOptions (fieldKey)
open TemporalStringPrecision (Bound bound)
open TemporalLex (Reader take word string arrow)
open Objects.Temporal.Options (Measure Group Field)
open Resolution (singular plural names guard_true)
open TemporalInvalid (Op)
open TemporalRoundUnits (Added)

open TemporalTypes (Available Walk Action)
open Assign (indexKey lengthKey)
variable {S : Type}

def putField (x : V) (w t : World S) :=
  ∃ f, x = value f ∧ Installs w [f] t

def dropField (strict : Bool) (x : V) (w t : World S) :=
  ∃ f, x = value f ∧ Cleans strict w [f] t

inductive Iterates (step : Action S) : World S → List Field → World S → Prop where
  | done : Iterates step w [] w
  | more {f} :
      (∀ o, w.heap.node 8 = some o → t.heap.node 8 = some o) →
      step (value f) w t → Iterates step t fs z → Iterates step w (f::fs) z

variable {w t z : World S} {q : Shape} {fs : List Field} {i : Nat}
  {step : Action S}

theorem installation (loop : Installs w fs t) : Iterates putField w fs t := by
  induction loop with
  | done => exact .done
  | @step w _ o f _ node fresh missing applied _ ih =>
    refine .more ?_ ⟨f,rfl,.step node fresh missing applied .done⟩ ih
    intro table hit
    have held := ((World.push_preserves w {} none).2 _ _ hit).1
    exact (Heap.node_setNode_other _ (by decide : (8 : Nat) ≠ 1) _).trans held

theorem deletion {strict : Bool} (loop : Cleans strict w fs t) :
    Iterates (dropField strict) w fs t := by
  induction loop with
  | done => exact .done
  | step removed result _ ih =>
    have one := Cleans.step removed result .done
    exact .more (fun _ hit => (one.frame (by decide : (8 : Nat) ≠ 1)).1.trans hit)
      ⟨_,rfl,one⟩ ih

def Position (q : Shape) (i : Nat) (fs : List Field) : Prop :=
  i + (fs.map value).length = q.items.length ∧
  ∀ j x, Arrays.slot ((fs.map value).map some) j = some x →
    Arrays.slot (q.items.map some) (i+j) = some x

theorem initial (q : Shape) : Position q 0 q.props := by
  refine ⟨Nat.zero_add _,?_⟩
  intro j _ slot
  rw [Nat.zero_add]
  exact slot

theorem Iterates.loop (run : Iterates step w fs t) (table : w.heap.node 8 = some q.table)
    (items : Position q i fs) :
    Walk step 8 q.items.length w i (fs.map value) t ∧ t.heap.node 8 = some q.table := by
  induction run generalizing i with
  | done =>
    have ix : i = q.items.length := items.1
    subst i
    exact ⟨.done (IntrinsicOwn.reads (w := true) (e := false) (c := false) table rfl),table⟩
  | @more w t fs z f keep action _ ih =>
    have bound : i < q.items.length := by
      rw [← items.1,List.map_cons,List.length_cons,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    have next : Position q (i+1) fs := by
      refine ⟨?_,?_⟩
      · rw [Nat.add_right_comm]; exact items.1
      intro j x slot
      rw [Nat.add_right_comm,Nat.add_assoc]
      exact items.2 (j+1) x slot
    have lit : Arrays.literal (some realm.arrayProto) (q.items.map some) = some q.table := by
      cases q <;> rfl
    have size : q.items.length ≤ Arrays.maxLength := by cases q <;> decide
    have slot := items.2 0 (value f) rfl
    have read := Arrays.literal_slot lit i (Nat.lt_of_lt_of_le bound size)
    rw [Nat.add_zero] at slot
    rw [slot] at read
    obtain ⟨tail,last⟩ := ih (keep _ table) next
    exact ⟨.more (IntrinsicOwn.reads (w := true) (e := false) (c := false) table rfl) bound
      (IntrinsicOwn.reads table read) action tail,last⟩

end JsProof.Test262.TemporalShorthand
