import ObjectIntlDateFractionMap
import ObjectIntlSignLocale

/-!
Retain the actual NumberFormat type and value records. Erase only the
unused type labels when transporting dense-array identities and the
value read to the shared DateFraction empty-separator join theorem.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NumberRebuild
open Sign (Parts Piece)
open DatePlain (ids Entry text)
open DateFraction (pick)
open ArrayJoin (item)

def record (p : Piece) : Object :=
  {properties := [(Options.field "type",.fresh (text p.1)),(Options.field "value",.fresh (text p.2))]}

def dropKey (p : Piece) : Entry := ⟨.literal,p.2⟩
def erased (ps : Parts) := ps.map dropKey
def formatted (ps : Parts) := ps.flatMap Prod.snd

def heap (ps : Parts) : Heap Unit :=
  ⟨ArrayJoin.Dense.array id (ids 1 (erased ps))::ps.map record,()⟩

theorem spelling (ps : Parts) : DatePlain.render (erased ps) = formatted ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p.2 ++ DatePlain.render (erased ps) = p.2 ++ formatted ps
    rw [ih]

theorem index {ps : Parts} {j e} (hit : item ps j = some e) :
    item (erased ps) j = some (dropKey e) ∧
    (heap ps).node (j+1) = some (record e) := by
  induction ps generalizing j with
  | nil => cases hit
  | cons p ps ih =>
    cases j with
    | zero => cases hit;exact ⟨rfl,rfl⟩
    | succ n => exact ih hit

structure Reads (ps : Parts) : Prop where
  created : Arrays.literal none ((ids 1 (erased ps)).map some) =
    some (ArrayJoin.Dense.array id (ids 1 (erased ps)))
  indexed : ∀ i p, item ps i = some p →
    (heap ps).node (i+1) = some (record p) ∧
    pick (erased ps) (.object (i+1)) = text p.2 ∧
    ∀ call, Get call (heap ps) 0 (Assign.indexKey i) (.object 0) 1
      (.normal (.object (i+1)),heap ps) ∧
    Get call (heap ps) (i+1) (Options.field "value") (.object (i+1)) 1
      (.normal (pick (erased ps) (.object (i+1))),heap ps)

theorem reads {ps : Parts} (small : ps.length ≤ Arrays.maxLength) : Reads ps := by
  have bound : (ids 1 (erased ps)).length ≤ Arrays.maxLength := by
    rw [DatePlain.length,erased,List.length_map]; exact small
  have node : (heap ps).node 0 = some (ArrayJoin.Dense.array id (ids 1 (erased ps))) := rfl
  refine ⟨?_,?_⟩
  · rw [Arrays.literal,List.length_map,ite_eq_left bound];rfl
  intro j p hit
  obtain ⟨value,stored⟩ := index hit
  have position := DatePlain.position value 1
  rw [Nat.add_comm 1 j] at position
  have result : pick (erased ps) (.object (j+1)) = text p.2 := by rw [pick,value];rfl
  refine ⟨stored,result,?_⟩
  intro call
  rw [result]
  exact ⟨⟨_,.own node (ArrayJoin.Dense.property id bound position),.data⟩,⟨_,.own stored rfl,.data⟩⟩

end JsProof.Objects.Intl.NumberRebuild
