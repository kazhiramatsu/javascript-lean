import FlowTemporalStringPrecisionOptions

/-!
The renderer can only succeed with the retained payload and the
setting obtained from all the observed Get operations. The converse
uses the actual return check, since Printed need not by itself imply
that this implementation of printValue supports the payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringPrecisionComposition
open Objects Objects.Temporal TemporalStringPrecision
open GeneratorMeta (V key)
open Objects.Temporal.Options (Step)
open Objects.Temporal.StringPrecision (Setting printValue Printed)
open TemporalInvalid (Live Realm)
open TemporalPrecision (Bag Pristine)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
variable {S : Type} {r : Realm} {w u t z : World S} {sys : Machine S}
  {strict : Bool} {i j fn : ObjectId} {v : Payload} {f : Family}
  {b : Bag} {cfg : Setting} {q : Query} {p : TemporalStringPrecision.Program}
  {xs ys : List Query}

open TemporalInvalidComposition (ready ready_iff gate gate_step)
open TemporalDeltaComposition (stored stored_iff)
open TemporalInvalid (text)
variable {next : Code S Unit}

def saved (r : Realm) (v : Payload) (i : ObjectId) : Code S Unit :=
  seq (ready r v.family i) (stored i v)

theorem saved_iff :
    Flow.Runs sys (saved r v i) w () t ↔ Saved r w v i ∧ w = t := by
  rw [saved,seq_iff]
  constructor
  · rintro ⟨_,head,tail⟩
    obtain ⟨obj,rfl⟩ := ready_iff.mp head
    obtain ⟨value,eq⟩ := stored_iff.mp tail
    exact ⟨⟨obj,value⟩,eq⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,ready_iff.mpr ⟨h.ready,rfl⟩,stored_iff.mpr ⟨h.content,rfl⟩⟩

theorem saved_step :
    Flow.Runs sys (seq (saved r v i) next) w () t ↔
      Saved r w v i ∧ Flow.Runs sys next w () t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,check,ok⟩
    obtain ⟨h,rfl⟩ := saved_iff.mp check
    exact ⟨h,ok⟩
  · exact fun ⟨h,ok⟩ => ⟨_,saved_iff.mpr ⟨h,rfl⟩,ok⟩

def Returned (w : World S) (v : Payload) (i j : ObjectId) (q : Query) : Prop :=
  enter w.slots (.require v.family) (.object i) [.object j] w.heap
    (TemporalStringPrecision.render w v j q) =
      some (.normal (TemporalInvalid.text q.expected),w.heap)

theorem reply_iff (kept : Saved r w v i) (read : Resolved w j v.family q.bag cfg) :
    Returned w v i j q ↔ printValue cfg v q.expected = true := by
  rw [Returned,accepted kept.ready.branded]
  unfold TemporalStringPrecision.render
  rw [kept.content]
  dsimp only
  rw [ite_eq_left (And.intro rfl rfl),evaluated read]
  dsimp only
  cases printValue cfg v q.expected with
  | true => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | false => exact ⟨fun h => (by cases h),fun h => by cases h⟩

def invoke (r : Realm) (v : Payload) (i j : ObjectId) (q : Query) : Code S Unit :=
  seq (saved r v i) <| seq (gate (site v.family) i [.object j]) <|
    (select j v.family q.bag).bind fun cfg => ensure (printValue cfg v q.expected)

theorem invoke_iff :
    Flow.Runs sys (invoke r v i j q) w () t ↔ Saved r w v i ∧
      (∃ cfg, Resolved w j v.family q.bag cfg ∧ Printed cfg v q.expected) ∧
      Returned w v i j q ∧ w = t := by
  rw [invoke,saved_step,gate_step,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨h,_,cfg,_,read,print⟩
    obtain ⟨got,rfl⟩ := select_iff.mp read
    obtain ⟨ok,rfl⟩ := ensure_iff.mp print
    exact ⟨h,⟨cfg,got,StringPrecision.printed ok⟩,(reply_iff h got).mpr ok,rfl⟩
  · rintro ⟨h,⟨cfg,read,_⟩,value,rfl⟩
    exact ⟨h,(fun _ k => accepted h.ready.branded _ _ k),cfg,_,
      select_iff.mpr ⟨read,rfl⟩,ensure_iff.mpr ⟨(reply_iff h read).mp value,rfl⟩⟩

end JsProof.Test262.TemporalStringPrecisionComposition
