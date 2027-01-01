import FlowTemporalDistanceCall

/-!
A source fragment can produce a declaration only in the date,
calendar or options sublanguage. Obtain this syntactically, without
requiring the checker to have succeeded first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistanceComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalDistance (Action)
variable {xs ys : List Action} {x : Call}

def allowed : Action → Bool
  | .plain s => TemporalMatrix.allowed s
  | .assertion _ => true

theorem fragment {raw : String} {item : Action} (h : TemporalDistance.read c raw = some item) :
    allowed item = true := by
  unfold TemporalDistance.read at h
  cases lex : TemporalLex.lexAll raw with
  | error _ => rw [lex] at h; cases h
  | ok ts =>
    rw [lex] at h
    dsimp only at h
    cases lead : TemporalLex.take
      [.word "TemporalHelpers",.dot,.word "assertDuration",.lp] ts with
    | some t =>
      rw [lead] at h
      obtain ⟨⟨_,_⟩,_,h⟩ := Assign.bind_some_iff.mp h
      obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
      obtain ⟨⟨_,_⟩,_,h⟩ := Assign.bind_some_iff.mp h
      obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
      obtain ⟨⟨_,_⟩,_,h⟩ := Assign.bind_some_iff.mp h
      obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
      obtain ⟨⟨_,_⟩,_,h⟩ := Assign.bind_some_iff.mp h
      obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
      obtain ⟨⟨_,_⟩,_,h⟩ := Assign.bind_some_iff.mp h
      obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
      obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp h
      cases h
      rfl
    | none =>
      rw [lead] at h
      obtain ⟨⟨s,t⟩,_,h⟩ := Assign.bind_some_iff.mp h
      cases t
      · cases s <;> cases h <;> rfl
      · cases h

theorem domain {raw : String} {initial : Bool}
    (source : IteratorFragments.Spells (TemporalDistance.read c) initial xs raw) :
    xs.all allowed = true := by
  induction source with
  | atom _ _ _ parsed => exact Bool.and_eq_true_iff.mpr ⟨fragment parsed,rfl⟩
  | pair _ _ left right => rw [List.all_append,left,right]; rfl

end JsProof.Test262.TemporalDistanceComposition
