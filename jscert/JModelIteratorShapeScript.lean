import JModelCommandProfiles
import Test262IteratorShape

/-! A rejected Iterator construction leaves no phantom allocation.
A following subclass assertion must use the id of the installed class. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorShapeScript
open Test262 Commands
open IteratorShape
variable {h z : IteratorShape.State} {xs : List Command} {strict : Bool} {src : String}

theorem single : Implements IteratorShape.run (fun s x t => IteratorShape.Step s t x) :=
  step_iff

theorem sequence_iff : Steps h xs z ↔ Trace IteratorShape.run h xs z := by
  apply from_steps single
  · intro a b
    constructor
    · intro ok; cases ok; rfl
    · rintro rfl; exact .nil
  · intro a l rest b
    constructor
    · intro ok
      cases ok with
      | next hit tail => exact ⟨_,hit,tail⟩
    · rintro ⟨_,hit,tail⟩; exact .next hit tail

def observed (p : IteratorShape.Program) := p.body ≠ []

theorem parsed_observation {tokens p} (accept : parse tokens = some p) : observed p := by
  unfold parse at accept
  cases Read.declare tokens with
  | mk head ts =>
    obtain ⟨xs,_,hit⟩ := GeneratorMeta.unpack accept
    cases xs with
    | nil => cases hit
    | cons x rest =>
      cases hit
      unfold observed
      intro eq
      have empty := (List.append_eq_nil_iff.mp eq).2
      cases empty

theorem caught {xs ys b}
    (trace : Trace IteratorShape.run h (xs ++ .attempt b :: ys) z) :
    ∃ s, Trace IteratorShape.run h xs s ∧
      construct s.heap (if b then some IteratorPlan.iterCtor else none) =
        some (.typeError,s.heap) ∧ Trace IteratorShape.run s ys z := by
  obtain ⟨s,t,before,hit,after⟩ := at_call.mp trace
  obtain ⟨rfl,thrown⟩ := base_iff.mp hit
  exact ⟨_,before,thrown,after⟩

theorem at_instance {xs ys own expected}
    (trace : Trace IteratorShape.run h (xs ++ .subclass own expected :: ys) z) :
    ∃ s id heap, Trace IteratorShape.run h xs s ∧ s.cls = some id ∧
      InstanceOf s.heap id own expected heap ∧ Trace IteratorShape.run {s with heap} ys z := by
  obtain ⟨s,t,before,hit,after⟩ := at_call.mp trace
  obtain ⟨id,bound,heap,checked,rfl⟩ := step_iff.mp hit
  exact ⟨s,id,heap,before,bound,checked,after⟩

def Script := File lexAll parse (fun _ => some ({} : IteratorShape.State))
  IteratorShape.Program.body IteratorShape.run observed

theorem file : IteratorShape.Pass strict src ↔ Script strict src :=
  fresh_file (rel := Steps) (items := IteratorShape.Program.body) parsed_observation sequence_iff

end JsProof.JSCert.Registered.IteratorShapeScript
