import Test262ClassAccessors

/- Getter and setter exceptions retain the changing heap, including
   earlier writes to the captured binding. No expected-exception check
   succeeds merely because the evaluator or a brand check failed. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes
open Values Objects

theorem getter_throws (f : Apply) (h after : Store) (a : Address)
    (getter : ObjectId) (error : Objects.Value)
    (slot : findSlot h a = some (.getter getter) ∨
      ∃ setter, findSlot h a = some (.accessor getter setter))
    (raised : f getter a.receiver .undef h = some (.throwValue error,after)) :
    privateRead f h a = some (.throwValue error,after) ∧
      ∀ v, privateCall f h a v = some (.throwValue error,after) := by
  rcases slot with installed | ⟨setter,installed⟩
  all_goals
    constructor
    · simp only [privateRead,installed,raised]
    · intro v
      simp only [privateCall,installed,raised]
      rfl

theorem setter_throws (f : Apply) (h after : Store) (a : Address)
    (setter : ObjectId) (v : Datum) (error : Objects.Value)
    (slot : findSlot h a = some (.setter setter) ∨
      ∃ getter, findSlot h a = some (.accessor getter setter))
    (raised : f setter a.receiver v h = some (.throwValue error,after)) :
    privateWrite f h a v = some (.throwValue error,after) := by
  rcases slot with installed | ⟨getter,installed⟩
  all_goals
    simp only [privateWrite,installed,raised]
    rfl

def captureThenRaise (message : Text) : Body :=
  ⟨some (.capture .parameter),.raiseHarness message⟩

theorem setter_effect_before_throw (n : Nat) (h : Store) (a : Address)
    (setter : ObjectId) (v : Datum) (message : Text)
    (slot : findSlot h a = some (.setter setter) ∨
      ∃ getter, findSlot h a = some (.accessor getter setter))
    (closure : lookup setter h.extra.functions = some ⟨a.owner,captureThenRaise message⟩) :
    ∃ id after, privateWrite (applyCode (n+1)) h a v = some (.throwValue (.object id),after) ∧
      after.extra.cell = v ∧ (∀ address, findSlot after address = findSlot h address) := by
  obtain ⟨_,_,_,id,after,_,raised,_,_,_,cell,slots⟩ := throw_fresh (saved h v) message
  refine ⟨id,after,setter_throws _ _ _ _ setter v _ slot ?_,cell,slots⟩
  rw [lexical_receiver n h setter a.receiver v _ closure]
  exact congrArg some raised

theorem field_throws (f : Apply) (receiver owner : ObjectId) (h after : Store)
    (field : Field) (rest : List Field) (error : Objects.Value)
    (failed : perform f h ⟨owner,receiver,.undef⟩ field.init = some (.throwValue error,after)) :
    initFields f receiver owner h (field::rest) = some (.throwValue error,after) := by
  simp only [initFields,failed]
  rfl

theorem layer_throws (f : Apply) (receiver : ObjectId) (h after : Store)
    (current : Layer) (later : List Layer) (error : Objects.Value)
    (failed : initLayer f receiver h current = some (.throwValue error,after)) :
    initializeAll f receiver h (current::later) = some (.throwValue error,after) := by
  simp only [initializeAll,failed]
  rfl

theorem thrown_harness_required (f : Apply) (h : Store) (t : Attempt) (ss : List Statement)
    (final : Store) (done : Completes f h (.throwsHarness t::ss) final) :
    ∃ c next, t.run f h = some (c,next) ∧ HarnessException next c ∧
      Completes f next ss final := by
  cases done with
  | step observed accepted rest =>
    cases ht : t.run f h with
    | none => simp only [observe,ht] at observed; cases observed
    | some pair =>
      obtain ⟨c,next⟩ := pair
      simp only [observe,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at observed
      obtain ⟨rfl,rfl⟩ := observed
      refine ⟨c,next,rfl,(recognized_iff next c).mp ?_,rest⟩
      cases status : isHarnessError next c with
      | true => rfl
      | false =>
        rw [status] at accepted
        cases accepted with
        | assertion result => cases result

theorem distinct_type_error (h : Store) : ¬HarnessException h .typeError := by
  intro recognized
  cases (recognized_iff h _).mpr recognized

theorem distinct_primitive (h : Store) (v : Datum) :
    ¬HarnessException h (.throwValue (.primitive v)) := by
  intro recognized
  cases (recognized_iff h _).mpr recognized

end JsProof.Test262.Classes
