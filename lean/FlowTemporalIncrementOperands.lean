import FlowTemporalIncrementDefine

/-!
Construct operands in source order before deciding which identity
is used as receiver. With a single operand the same identity is
retained as the unused second slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalIncrementComposition
open Objects Objects.Temporal TemporalIncrement
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalOptions (Clean fieldKey)
open Values (Number Text)
open GeneratorMeta (V key)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff deterministic)
open Flow (Runs)
variable {S A : Type} {sys : Machine S} {w t u h : World S} {r : Realm}
  {i j d : ObjectId} {p : TemporalIncrement.Program} {l : Layout} {f : Options.Field}
  {v : Objects.Value} {x : Number} {s : Text} {e : TemporalIncrement.Expr}
  {strict : Bool} {global : Object} {ids : Ids} {xs ys : List TemporalIncrement.Expr}


open TemporalInvalidComposition (construct construct_iff)

def operands (r : Realm) (p : TemporalIncrement.Program) : Code S (ObjectId × ObjectId) :=
  (construct r p.first.input).bind fun i =>
    match p.second with
    | none => seq (ensure p.receiverFirst) (.done (i,i))
    | some other => (construct r other.input).bind fun j =>
      .done (if p.receiverFirst then i else j, if p.receiverFirst then j else i)

theorem operands_iff : Runs sys (operands r p) w (i,j) t ↔ Operands r w p i j t := by
  rw [operands,Runs.bind_iff]
  constructor
  · rintro ⟨a,u,first,last⟩
    cases second : p.second with
    | none =>
      rw [second] at last
      obtain ⟨ordered,done⟩ := (test ensure_iff).mp last
      cases done
      exact .one (construct_iff.mp first) second ordered
    | some other =>
      rw [second] at last
      obtain ⟨b,v,made,done⟩ := Runs.bind_iff.mp last
      cases done
      exact .two (construct_iff.mp first) second (construct_iff.mp made)
  · intro given
    cases given with
    | one first other order =>
      rw [other]
      exact ⟨_,_,construct_iff.mpr first,seq_iff.mpr ⟨_,ensure_iff.mpr ⟨order,rfl⟩,.done⟩⟩
    | two first other last =>
      rw [other]
      exact ⟨_,_,construct_iff.mpr first,Runs.bind_iff.mpr ⟨_,_,construct_iff.mpr last,.done⟩⟩

theorem operands_frame (given : Operands r w p i j t) : w.extendsHeap t := by
  cases given with
  | one first => exact TemporalInvalidComposition.construction_preserves first
  | two first _ last =>
    exact World.append (TemporalInvalidComposition.construction_preserves first)
      (TemporalInvalidComposition.construction_preserves last)

end JsProof.Test262.TemporalIncrementComposition
