import Test262InheritedDispatch

/-! Every assertion is checked in the same realm as the method call.
In particular, a caught exception cannot hide the prefix of a mutation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.InheritedScripts
open Objects CallbackScripts

def Accepts (functions : Table) (observation : Observe)
    (out : Outcome CallbackScripts.State V) (after : Realm) : Prop :=
  match observation with
  | .same neg expected =>
    ∃ x y, out.1 = .normal x ∧ Computes functions out.2 expected y after ∧
      (if neg then x ≠ y else x = y)
  | .throws fault => SearchEffects.matchesError out.2 fault out.1 = true ∧ out.2 = after
  | other => other.accept functions out = some after

theorem accept_iff (functions : Table) (observation : Observe)
    (out : Outcome CallbackScripts.State V) (after : Realm) :
    observation.accept functions out = some after ↔ Accepts functions observation out after := by
  obtain ⟨out,t⟩ := out
  cases observation with
  | bind | drop | truth => rfl
  | throws fault =>
    rw [Observe.accept,Accepts]
    dsimp only
    cases e : SearchEffects.matchesError t fault out with
    | true => exact ⟨fun eq => ⟨rfl,Option.some.inj eq⟩,fun h => congrArg some h.2⟩
    | false => exact ⟨fun eq => (by cases eq),fun h => (by cases h.1)⟩
  | same neg expected =>
    cases out with
    | normal x =>
      rw [Observe.accept,Accepts]
      dsimp only
      constructor
      · intro ok
        obtain ⟨⟨y,final⟩,ran,test⟩ := Assign.bind_some_iff.mp ok
        dsimp only at test
        split at test
        · next yes =>
          cases test
          exact ⟨x,y,rfl,(expr_iff _ _ _ _ _).mp ran,(ArrayScripts.same_iff _ _ _).mp yes⟩
        · cases test
      · rintro ⟨v,y,eq,ran,same⟩
        cases eq
        refine Assign.bind_some_iff.mpr ⟨_,(expr_iff _ _ _ _ _).mpr ran,?_⟩
        exact ite_eq_left ((ArrayScripts.same_iff _ _ _).mpr same)
    | typeError | throwValue =>
      exact ⟨fun no => (by cases no),fun ⟨_,_,eq,_⟩ => (by cases eq)⟩

def Performs (functions : Table) (h : Realm) (s : Command) (after : Realm) : Prop :=
  match s with
  | .plain stmt => CallbackScripts.Performs functions h stmt after
  | .method d => ∃ out, Dispatched functions h d out ∧ Accepts functions d.result out after
  | .brand id expected => ∃ v, SearchEffects.lookup h id = some v ∧
      Arrays.Classifies brands h v (.normal expected) ∧ h = after

theorem step_iff (functions : Table) (h : Realm) (s : Command) (after : Realm) :
    step functions h s = some after ↔ Performs functions h s after := by
  cases s with
  | plain stmt => exact CallbackScripts.step_iff _ _ _ _
  | method d =>
    rw [step,Assign.bind_some_iff,Performs]
    constructor
    · rintro ⟨out,ran,accepted⟩
      exact ⟨out,dispatch_iff.mp ran,(accept_iff _ _ _ _).mp accepted⟩
    · rintro ⟨out,ran,accepted⟩
      exact ⟨out,dispatch_iff.mpr ran,(accept_iff _ _ _ _).mpr accepted⟩
  | brand id expected =>
    rw [step,Performs]
    constructor
    · intro done
      obtain ⟨v,found,ok⟩ := Assign.bind_some_iff.mp done
      split at ok
      · next yes => exact ⟨v,found,brand_iff.mp yes,Option.some.inj ok⟩
      · cases ok
    · rintro ⟨v,found,kind,rfl⟩
      exact Assign.bind_some_iff.mpr ⟨v,found,ite_eq_left (brand_iff.mpr kind)⟩

inductive Sequence (functions : Table) : Realm → List Command → Realm → Prop where
  | done : Sequence functions h [] h
  | next : Performs functions h s next → Sequence functions next ss final →
      Sequence functions h (s :: ss) final

theorem run_iff (functions : Table) (h : Realm) (ss : List Command) (t : Realm) :
    run functions h ss = some t ↔ Sequence functions h ss t := by
  induction ss generalizing h with
  | nil => exact ⟨fun eq => by cases eq; exact .done,fun steps => by cases steps; rfl⟩
  | cons s tail ih =>
    rw [run,Assign.bind_some_iff]
    constructor
    · rintro ⟨next,first,rest⟩
      exact .next ((step_iff _ _ _ _).mp first) ((ih _).mp rest)
    · intro ran
      cases ran with
      | next first rest => exact ⟨_,(step_iff _ _ _ _).mpr first,(ih _).mpr rest⟩

theorem Sequence.deterministic {functions : Table} {h a b : Realm} {ss : List Command}
    (left : Sequence functions h ss a) (right : Sequence functions h ss b) : a = b :=
  Option.some.inj (((run_iff _ _ _ _).mpr left).symm.trans ((run_iff _ _ _ _).mpr right))

end JsProof.Test262.InheritedScripts
