import Test262TemporalShorthandPrototype

/-!
Each successful delete feeds its actual heap to the next iteration of
the finally loop. The final projection of Object.prototype is exactly
the original one. Getter objects and unrelated nodes are untouched.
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

variable {S : Type}

/-- A normal receiver inheriting from this prototype would call the
getter with its own identity. This is a property of the installed
accessor, independent of how a host implements throwing functions. -/
inductive Armed (w : World S) : ObjectId → List Field → Prop where
  | done : Armed w g []
  | step :
      w.heap.node g = some {} →
      (∀ receiver calls, Get calls w.heap 1 (fieldKey f) receiver 2
        (calls g receiver [] w.heap)) →
      Armed w (g+1) fs → Armed w g (f::fs)

theorem armed (q : Shape) (f : Family) : Armed (q.active f) 9 q.props := by
  have node := poisoned q f
  cases q <;> repeat' first
    | exact .done
    | refine .step rfl (fun _ _ => ⟨_,Search.own node rfl,Objects.Read.getter⟩) ?_

inductive Cleans (strict : Bool) : World S → List Field → World S → Prop where
  | done : Cleans strict w [] w
  | step {h : Heap S} :
      Deletion.Removed w.heap 1 (fieldKey f) (.normal true,h) →
      Deletion.enforce strict (.normal true,h) = (.normal true,h) →
      Cleans strict {w with heap := h} fs t → Cleans strict w (f::fs) t

variable {w t : World S} {q : Shape} {o : Object} {fs : List Field}
  {f : Field} {g : ObjectId}

theorem remove {strict : Bool} (hit : w.heap.node 1 = some o)
    (own : o.own (fieldKey f) = some (trap g))
    (next : ∀ u : World S, u.heap.node 1 = some (o.erase (fieldKey f)) →
      ∃ v, Cleans strict u fs v ∧ v.heap.node 1 = some {}) :
    ∃ t, Cleans strict w (f::fs) t ∧ t.heap.node 1 = some {} := by
  let o' := o.erase (fieldKey f)
  obtain ⟨v,done,empty⟩ := next (state w o') (Heap.node_setNode hit o')
  exact ⟨v,.step (.erase hit own rfl) rfl done,empty⟩

theorem restored (strict : Bool) (node : w.heap.node 1 = some q.poison) :
    ∃ v, Cleans strict w q.props v ∧ v.heap.node 1 = some {} := by
  cases q <;> repeat' first
    | exact ⟨_,.done,node⟩
    | refine remove node rfl ?_; clear node; intro w node

theorem Cleans.frame {strict : Bool} (h : Cleans strict w fs t) (ne : g ≠ 1) :
    t.heap.node g = w.heap.node g ∧ t.internal g = w.internal g := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | step head _ _ ih => exact ⟨ih.1.trans (head.frame ne).1,ih.2⟩

end JsProof.Test262.TemporalShorthand
