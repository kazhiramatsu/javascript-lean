import ObjectIntlDurationRowLoop

/-!
The direct parts comparator always performs Get on unit. An absent own unit and prototype miss yield undefined. The two fresh arrays carry distinct records. Only length and three fields per output part are compared.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
namespace Rows
open Values (Number)
open ArrayJoin (item)

def fields (p : DisplayPart) : List Value :=
  [.primitive (.text p.kind),.primitive (.text p.value),(unitEntry p).getD .undef]

inductive FieldLoop {S : Type} (h : Heap S) (a b : ObjectId) (size : Nat) :
    Nat → Bucket → List Value → Prop where
  | done : FieldLoop h a b size size [] []
  | next : i < size →
      (Number.ofNat (i+1)).finiteUnits = some (false,(i+1)*2^1074) →
      Entry h a x i p → Entry h b y i p → x ≠ y →
      FieldLoop h a b size (i+1) ps continuation →
      FieldLoop h a b size i (p::ps) (fields p ++ continuation)

variable {S : Type} {h u : Heap S} {a b : ObjectId} {ps : Bucket}

theorem every {i size xs} (w : Walk false h a b size i ps xs) :
    FieldLoop h a b size i ps (ps.flatMap fields) := by
  induction w with
  | endOfArray => exact .done
  | step test exactIndex left right diff _ _ _ ih =>
    rw [List.flatMap_cons]
    exact .next test exactIndex left right diff ih

def sequence (ps : Bucket) := pos ps.length :: ps.flatMap fields

theorem size (ps : Bucket) : (sequence ps).length = 3 * ps.length + 1 := by
  have body : (ps.flatMap fields).length = 3 * ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,ih,Nat.mul_succ,Nat.add_comm]
      rfl
  rw [sequence,List.length_cons,body]

structure FieldsCompared (h : Heap S) (ps expected : Bucket) : Prop where
  equal : ps = expected
  execution : ∃ u a b, Both h u a b ps ∧ FieldLoop u a b ps.length 0 ps (ps.flatMap fields)
  assertions : (sequence ps).length = 3 * ps.length + 1
  passed : SameSchedule (sequence ps) (sequence expected)

theorem allFields {expected} (eq : ps = expected) (h0 : h.node 0 = some {})
    (small : ps.length ≤ Arrays.maxLength) : FieldsCompared h ps expected := by
  obtain ⟨u,a,b,done⟩ := both h0 small
  exact ⟨eq,⟨u,a,b,done,every (walk false small done)⟩,size ps,agreement (congrArg sequence eq)⟩

end Rows

end JsProof.Objects.Intl.Duration.Render
