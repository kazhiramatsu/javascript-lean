import ObjectLiteralMatrixChecked

/-! A fresh Object.entries result is consumed in order. Each row is a
two-element dense array. The next row observes the actual heap after
the complete inner list, including allocated match arrays. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralMatrix
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open LiteralCallback (Body Fits)
open LiteralCursor (heap)
open Enumerate (Fields Rows Visible namesOf item create created)

structure Loop where
  miss : Bool
  inputs : List Query
  deriving Repr, Lean.ToExpr, DecidableEq

def Loop.valid (g : Loop) : Bool := g.inputs.all (Query.valid g.miss)

inductive Traversed (g : Loop) :
    Heap Unit → ObjectId → List Row → List Value → Heap Unit → Prop where
  | nil {h next} : Traversed g h next [] [] h
  | cons {h i id u rest items t} {row : Row} : Dense h i (item row.name (.object id)) →
      Iterated id row g.miss h g.inputs u →
      Traversed g u (id+1) rest items t →
      Traversed g h id (row::rest) (.object i::items) t

def Closures (h : Heap Unit) (id : ObjectId) (rs : List Row) :=
  ∀ i, i < rs.length → h.node (id+i) = some LiteralCursor.function

variable {h t : Heap Unit} {id : ObjectId} {g : Loop} {rs : List Row} {items : List Value}
  {xs : List Object}

theorem Traversed.kept (done : Traversed g h id rs items t) : Keeps h t := by
  induction done with
  | nil => exact Keeps.refl _
  | cons _ step _ ih => exact Keeps.trans step.kept ih

theorem traverse (ok : g.valid = true) (ready : ∀ r ∈ rs, Ready r)
    (here : Closures (world xs) id rs) (packed : Packed (world xs) (fields id rs) items) :
    ∃ ys, Traversed g (world xs) id rs items (world ys) := by
  have valid : ∀ v ∈ g.inputs, Checked g.miss v := fun _ h =>
    checked (accepted (test := Query.valid g.miss) ok h)
  induction rs generalizing id items xs with
  | nil =>
    rw [fields] at packed
    cases packed
    exact ⟨xs,.nil⟩
  | cons r rest ih =>
    rw [fields] at packed
    cases packed with
    | cons pair tail =>
      have node := here 0 (Nat.succ_pos _)
      obtain ⟨ys,done⟩ := iterate (ready r (List.mem_cons_self ..)) valid node
      have more : Closures (world ys) (id+1) rest := by
        intro i lo
        rw [Nat.add_assoc,Nat.add_comm 1 i]
        exact done.kept (here (i+1) (Nat.succ_lt_succ lo))
      obtain ⟨zs,run⟩ := ih (fun _ h => ready _ (List.mem_cons_of_mem _ h))
        more (tail.kept done.kept)
      exact ⟨zs,.cons pair done run⟩

structure Completed (rs : List Row) (g : Loop) (h t : Heap Unit) : Prop where
  table : Present rs t
  effects : ∃ u id trace pairs,
    Enumerate.Enumerates (Enumerate.ordinary factory getter Assign.noBox)
      h (.enumerable .entries) (.object tableId) ⟨.normal id,u,trace⟩ ∧
    Dense u id pairs ∧ Traversed g u first rs pairs t

theorem complete (reg : Registered rs) (ok : g.valid = true) (here : Present rs (world xs)) :
    ∃ ys, Completed rs g (world xs) (world ys) := by
  obtain ⟨ys,made⟩ := entries reg here
  obtain ⟨id,trace,enum,pairs,allRows,contents⟩ := made.effects
  have mid := here.kept made.kept
  obtain ⟨zs,done⟩ := traverse ok reg.each mid.2 contents
  exact ⟨zs,mid.kept done.kept,_,id,trace,pairs,enum,allRows,done⟩

end JsProof.Objects.LiteralMatrix
