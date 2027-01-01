import FlowClassAbruptConvert
import Test262ComputedAbruptObserve

/-! The assertion requires a language exception and checks its kind on
    the resulting heap. No continuation is needed for a failing key. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.KeyAbruptFlow
open Values Objects KeyAbrupt
open Flow (Runs)
open Flow.Effect (Implements)

def accepts (h : Store) : Fault → KeyAbrupt.Expected → Bool
  | .typeError, .typeError => true
  | .unbound x, .reference => !Realm.names.contains x
  | .thrown v, .harness => isHarnessError h (.throwValue v)
  | _, _ => false

theorem accepts_iff {h : Store} {f : Fault} {e : KeyAbrupt.Expected} :
    accepts h f e = true ↔ Matches h f e := by
  constructor
  · intro ok
    cases f with
    | typeError => cases e <;> cases ok; exact .typeError
    | unbound x =>
      cases e with
      | reference =>
        rw [accepts] at ok
        apply Matches.reference
        cases h : Realm.names.contains x with
        | false => rfl
        | true => rw [h] at ok; cases ok
      | _ => cases ok
    | thrown v =>
      cases e with
      | harness => exact .harness ((recognized_iff _ _).mp ok)
      | _ => cases ok
  · intro hit
    cases hit with
    | typeError => rfl
    | reference absent => rw [accepts,absent]; rfl
    | harness known => exact (recognized_iff _ _).mpr known

def observe (scope : Scope) (a : Assertion) : Task KeyAbrupt.Observation :=
  (computed scope a.definition.term).bind fun out =>
  match out.status with
  | .ok _ => .blocked "expected a thrown completion"
  | .error fault => .read fun h =>
    if accepts h fault a.expected then .done ⟨a.expected,out.events⟩
    else .blocked "different exception"

variable {scope : Scope} {h t : Store} {a : Assertion} {o : KeyAbrupt.Observation}

theorem observe_iff :
    Runs machine (observe scope a) h o t ↔ Satisfied scope h a o t := by
  rw [observe,Runs.bind_iff]
  constructor
  · rintro ⟨⟨status,events⟩,u,first,last⟩
    cases status with
    | ok => cases last
    | error fault =>
      rw [Runs.read_iff] at last
      split at last
      · rename_i accepted
        cases last
        have made : KeyAbrupt.computed scope h a.definition.term = some ⟨.error fault,t,events⟩ :=
          (computed_iff _ _).mp first
        refine ⟨rfl,fault,_,made,rfl,accepts_iff.mp accepted,rfl,rfl,?_⟩
        intro k
        rw [Definition.attempt,made]
        rfl
      · cases last
  · obtain ⟨expected,events⟩ := o
    rintro ⟨eq,f,⟨result,after,seen⟩,run,err,matchError,log,store,_⟩
    dsimp only at eq err matchError log store
    subst expected result after seen
    refine ⟨⟨.error f,events⟩,t,(computed_iff _ _).mpr run,.read ?_⟩
    rw [ite_eq_left (accepts_iff.mpr matchError)]
    exact .done

theorem no_continuation (ran : Runs machine (observe scope a) h o t) :
    ∃ f, Matches t f a.expected ∧
      ∀ k, Runs machine (follow (computed scope a.definition.term) k)
        h ⟨.error f,o.events⟩ t := by
  obtain ⟨eq,f,⟨_,_,_⟩,run,err,kind,log,store,_⟩ := observe_iff.mp ran
  dsimp only at err kind log store
  subst_vars
  rw [eq] at kind
  exact ⟨f,kind,fun k => skipped ((computed_iff _ _).mpr run) k⟩

end JsProof.Test262.Classes.KeyAbruptFlow
