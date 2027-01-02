import JModelJSONCall
import Test262JSONCoercion
import FlowSeries
import FlowClassToPrimitiveExotic

/-!
Build each object from the empty receiver and dispatch @@toPrimitive
with a string hint, including ordinary fallback. An abrupt exit exposes
the post-call heap, its latest callback and the actual thrown identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONCoercionFile
open Test262 JSONCoercion Objects
open AsyncMachine (Ends)
open Flow.Linear (Code)

def install (e : OwnCheck.Element) : Code OwnCheck.State Unit :=
  ImmutableMachine.put fun s => e.install s receiver

def construct := Flow.Series.compile install

theorem built {s es t} : Ends (construct es) s () t ↔ Installs s es t := by
  induction es generalizing s with
  | nil =>
    rw [AsyncMachine.relation,construct,Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun h => by cases h; rfl⟩
  | cons e es ih =>
    rw [construct,Flow.Series.compile,ImmutableMachine.next]
    constructor
    · rintro ⟨_,one,rest⟩
      exact .step (ImmutableMachine.update.mp one) (ih.mp rest)
    · intro h
      cases h with
      | step one rest => exact ⟨_,ImmutableMachine.update.mpr one,ih.mpr rest⟩

def coerce : Code OwnCheck.State (Objects.Completion Objects.Value) :=
  Flow.Coercion.run (Flow.Coercion.methods OwnCheck.ops) OwnCheck.toPrimitive
    (some .string) (.object receiver)

theorem coerced {s c t} : Ends coerce s c t ↔ Converted s (c,t) := by
  rw [AsyncMachine.relation]
  exact Flow.Coercion.converts (Flow.Coercion.models _ _)

inductive Observes : Expect → Objects.Completion Objects.Value → OwnCheck.State → Prop where
  | returned (parsed : JSONCall.Record none (.scalar (.plain d)) e) :
      Observes (.json e) (.normal (.primitive d)) s
  | thrown (proof : HarnessError s errId) : Observes .userError (.throwValue (.object errId)) s
  | bad : Observes .typeError .typeError s

theorem observes {e c t} : Observes e c t ↔ Observed e (c,t) := by
  constructor
  · intro h
    cases h with
    | returned ok => exact .normal (JSONCall.record.mp ok)
    | thrown err => exact .raised err
    | bad => exact .wrongType
  · intro h
    cases h with
    | normal ok => exact .returned (JSONCall.record.mpr ok)
    | raised err => exact .thrown err
    | wrongType => exact .bad

def trial (query : JSONCoercion.Query) :=
  (construct query.fields).bind fun _ => coerce

theorem executed {q} :
    (∃ c t, Ends (trial q) fresh c t ∧ Observes q.want c t) ↔ Executed q := by
  constructor
  · rintro ⟨c,t,steps,done⟩
    obtain ⟨_,create,call⟩ := ImmutableMachine.next.mp steps
    exact ⟨_,(c,t),built.mp create,coerced.mp call,observes.mp done⟩
  · rintro ⟨s,⟨c,t⟩,create,call,done⟩
    exact ⟨c,t,ImmutableMachine.next.mpr ⟨s,built.mpr create,coerced.mpr call⟩,observes.mpr done⟩

def Evidence (p : JSONCoercion.Program) :=
  (!p.isEmpty) = true ∧ ∀ q ∈ p, ∃ c t, Ends (trial q) fresh c t ∧ Observes q.want c t

theorem evidence_iff {p} : Evidence p ↔ Verified p :=
  and_congr .rfl (forall_congr' fun _ => forall_congr' fun _ => executed)

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONCoercion.Pass strict src ↔ Accepted sys s JSONCoercion.lexAll JSONCoercion.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONCoercionFile
