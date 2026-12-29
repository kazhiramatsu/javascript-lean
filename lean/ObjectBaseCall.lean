import ObjectConstructorRealm

/-! Base [[Construct]] after evaluating the arguments and establishing
constructor capability. The callback closes over the arguments, receives
a fresh instance, and returns a value or undefined for fallthrough. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.BaseCall
open Outcome (after Follows)
open ConstructorRealm (Ops)

abbrev Body (S : Type) := ObjectId → Heap S → Option (Outcome S Value)
variable {S : Type} {ops : Ops S} {body : Body S}
  {target i j : ObjectId} {h t u : Heap S}

def selected (created : ObjectId) : Value → ObjectId
  | .object o => o
  | _ => created

def run (ops : Ops S) (body : Body S) (target : ObjectId) (h : Heap S) :=
  after (ConstructorRealm.create ops target h) fun receiver t =>
    after (body receiver t) fun v u => some (.normal (selected receiver v),u)

def Called (ops : Ops S) (body : Body S) (target : ObjectId) (h : Heap S) :=
  Follows (ConstructorRealm.Created ops target h) fun receiver t =>
    Outcome.Then (body receiver t) fun value u out =>
      out = (.normal (selected receiver value),u)

theorem run_iff : run ops body target h = some out ↔ Called ops body target h out := by
  apply Outcome.after_iff (fun _ => ConstructorRealm.create_iff)
  intro i t
  apply Outcome.then_iff
  intro v u
  exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩

theorem normal_iff :
    run ops body target h = some (.normal j,u) ↔
    ∃ i t v, ConstructorRealm.Created ops target h (.normal i,t) ∧
      body i t = some (.normal v,u) ∧ j = selected i v := by
  constructor
  · intro ok
    cases run_iff.mp ok with
    | normal made next =>
      cases next with
      | normal done eq => cases eq; exact ⟨_,_,_,made,done,rfl⟩
  · rintro ⟨i,t,v,made,done,rfl⟩
    exact run_iff.mpr (.normal made (.normal done rfl))

theorem primitive {d : Values.Datum}
    (made : ConstructorRealm.Created ops target h (.normal i,t))
    (returned : body i t = some (.normal (.primitive d),u)) :
    run ops body target h = some (.normal i,u) :=
  normal_iff.mpr ⟨_,_,_,made,returned,rfl⟩

theorem override_object (made : ConstructorRealm.Created ops target h (.normal i,t))
    (returned : body i t = some (.normal (.object j),u)) :
    run ops body target h = some (.normal j,u) :=
  normal_iff.mpr ⟨_,_,_,made,returned,rfl⟩

theorem failed_before {e : Value}
    (failed : ConstructorRealm.Created ops target h (.throwValue e,t)) :
    run ops body target h = some (.throwValue e,t) :=
  run_iff.mpr (.thrown failed)

theorem failed_after {e : Value}
    (made : ConstructorRealm.Created ops target h (.normal i,t))
    (failed : body i t = some (.throwValue e,u)) :
    run ops body target h = some (.throwValue e,u) :=
  run_iff.mpr (.normal made (.thrown failed))

end JsProof.Objects.BaseCall
