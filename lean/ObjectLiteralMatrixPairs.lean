import ObjectLiteralMatrixTable

/-! Pair and outer arrays are allocated by the existing enumeration
semantics. Preserve explicit length and element lookups through subsequent
allocations. Destructuring consumes the exact name and closure identity. -/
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

def Dense (h : Heap Unit) (id : ObjectId) (vs : List Value) :=
  ∃ o, h.node id = some o ∧ Arrays.lengthOf o = some (vs.length,true) ∧
    ∀ k, k < Arrays.maxLength →
      o.own (Assign.indexKey k) = (Enumerate.element vs k).map Descriptor.fresh

inductive Packed (h : Heap Unit) : Fields → List Value → Prop where
  | nil : Packed h [] []
  | cons : Dense h i (item name v) → Packed h fs rest →
      Packed h ((name,v)::fs) (.object i::rest)

variable {h t u : Heap Unit} {fs : Fields} {vs : List Value} {i : Nat}
  {rs : List Row} {events : List Enumerate.Event}

theorem dense (made : create factory h vs = some (i,t)) : Dense t i vs := by
  have array := created made
  obtain ⟨o,node,_,length,_⟩ := array.length
  refine ⟨o,node,length,?_⟩
  intro k small
  obtain ⟨a,actual,cell⟩ := array.index k small
  rw [Option.some.inj (node.symm.trans actual)]
  exact cell

theorem Dense.kept (here : Dense h i vs) (keep : Keeps h t) : Dense t i vs := by
  obtain ⟨o,node,len,cells⟩ := here
  exact ⟨o,keep node,len,cells⟩

theorem Packed.kept (here : Packed h fs vs) (keep : Keeps h t) : Packed t fs vs := by
  induction here with
  | nil => exact .nil
  | cons pair _ more => exact .cons (pair.kept keep) more

theorem packed (made : Rows factory tableId h fs vs t events) : Packed t fs vs := by
  induction made with
  | done => exact .nil
  | next built more later => exact .cons ((dense built).kept fun hit => more.kept hit) later

structure Enumerated (rs : List Row) (h t : Heap Unit) : Prop where
  kept : Keeps h t
  effects : ∃ id trace,
    Enumerate.Enumerates (Enumerate.ordinary factory getter Assign.noBox)
      h (.enumerable .entries) (.object tableId) ⟨.normal id,t,trace⟩ ∧
    ∃ pairs, Dense t id pairs ∧ Packed t (fields first rs) pairs

theorem entries {xs : List Object} (ok : Registered rs) (here : Present rs (world xs)) :
    ∃ ys, Enumerated rs (world xs) (world ys) := by
  obtain ⟨pairs,ys,events,rows⟩ := make_rows (fields first rs) xs
  have small := ok.small
  rw [← rows.length] at small
  obtain ⟨id,zs,arr⟩ := make ys small
  have retained : Keeps (world ys) (world zs) := fun hit => (created arr).preserves hit
  exact ⟨zs,fun hit => retained (rows.kept hit),
    id,_,rows.enumerated getter here.1 ok.order ok.visible arr,
    pairs,dense arr,(packed rows).kept retained⟩

end JsProof.Objects.LiteralMatrix
