import FlowTemporalInvalidMember

/-!
All invocation shapes share the same entry point. Offset options,
comparison operands and property bags can allocate before the attempt
reaches ISO conversion. The direct and receiver forms preserve the world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInvalidComposition
open Objects Objects.Temporal TemporalInvalid
open Values (Text)
open GeneratorMeta (V key num str)
open IntrinsicOwn (Reads HasSlot)
open TemporalWorld
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u : World S}
  {r : TemporalInvalid.Realm} {s : Site} {strict : Bool}
  {p : TemporalInvalid.Program} {v : V} {i j a : ObjectId} {x : Text}

def invoke (r : TemporalInvalid.Realm) (s : Site) (i : ObjectId) (x : Text) :
    Attempt → Code S Unit
  | .direct => ensure (decide (s.op = .fromString))
  | .offset m =>
    seq (ensure (decide (s.op = .fromString ∧ s.family = .zonedDateTime ∧ validOffset m = true)))
      ((allocate (options r m)).bind fun _ => .done ())
  | .compare first other => comparison r s i first other
  | .receiver =>
    seq (ensure (decide (s.op.proto = true ∧ s.op ≠ .toZonedDateTime)))
      (seq (member r s i) (gate s i [text x]))
  | .plainTimeBag => plainTime r s i x

variable {test : Attempt}

theorem invoke_iff : Runs sys (invoke r s i x test) w () t ↔ Invoked r s i x w test t := by
  cases test with
  | direct =>
    rw [invoke,ensure_iff,decide_eq_true_eq]
    constructor
    · rintro ⟨op,rfl⟩; exact .direct op
    · intro ok; cases ok with | direct op => exact ⟨op,rfl⟩
  | offset =>
    rw [invoke,test_step,decide_eq_true_eq,Runs.bind_iff]
    constructor
    · rintro ⟨⟨op,family,valid⟩,_,_,made,done⟩
      obtain ⟨rfl,rfl⟩ := allocate_iff.mp made
      cases done
      exact .offset op family valid
    · intro ok
      cases ok with
      | offset op family valid => exact ⟨⟨op,family,valid⟩,_,_,allocate_iff.mpr ⟨rfl,rfl⟩,.done⟩
  | compare => exact comparison_iff
  | receiver =>
    rw [invoke,test_step,decide_eq_true_eq,member_step,gate_iff]
    constructor
    · rintro ⟨⟨proto,op⟩,read,allowed,rfl⟩
      exact .receiver proto op read allowed
    · intro ok
      cases ok with
      | receiver proto op read allowed => exact ⟨⟨proto,op⟩,read,allowed,rfl⟩
  | plainTimeBag => exact plainTime_iff

theorem invoke_preserves (ok : Invoked r s i x w test t) : w.extendsHeap t := by
  cases ok with
  | direct | receiver => exact World.unchanged _
  | offset => exact World.push_preserves _ _ _
  | compare _ eval _ made => exact World.append (operand_preserves eval) (prior_preserves made)
  | plainTimeBag _ _ _ eq _ _ => subst t; exact World.push_preserves _ _ _

theorem invoke_trace : Trace (invoke r s i x test) w () t ↔ Invoked r s i x w test t :=
  trace_iff.trans invoke_iff

end JsProof.Test262.TemporalInvalidComposition
