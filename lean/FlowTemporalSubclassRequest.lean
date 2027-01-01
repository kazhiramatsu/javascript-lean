import FlowTemporalSubclassObserve

/-!
The call description is obtained from the parsed request alone. The table and
literal tests precede input construction. Request.invoke is the profile's
pure Temporal payload calculation. No trial heap or candidate result enters
this stage. Membership and exactness work in both directions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSubclassComposition
open Objects Objects.Temporal TemporalSubclass
open Values (Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
variable {S : Type} {w t u z : World S} {r : TemporalSubclass.Realm} {p : TemporalSubclass.Program}
  {strict : Bool} {sys : Machine S} {q : Request} {c : Trial} {cs ds : List Trial} {x : Payload}
  {y : ResultValue} {b : Option Payload} {i j k : ObjectId} {ids : List ObjectId}
  {self : V} {e : Expect}

open TemporalAccessorComposition (precise exact_args)

theorem selection : q.attached = true ↔
    ∃ m, m ∈ q.table ∧ m.owner = q.owner ∧ m.key = q.method := by
  refine ⟨TemporalBuiltin.selected,?_⟩
  rintro ⟨m,mem,owner,name⟩
  exact TemporalBuiltinComposition.accepts mem (Bool.and_eq_true _ _ |>.mpr
    ⟨decide_eq_true owner,decide_eq_true name⟩)

def describe (p : TemporalSubclass.Program) : Code S (Option Payload × ResultValue) :=
  seq (ensure p.request.attached) <|
    seq (ensure (p.request.arg.values.all precise)) <|
      (pick p.request.prepare).bind fun input =>
        (pick (p.request.invoke input)).bind fun out =>
          seq (ensure (decide (out.payload.family = p.request.family))) <|
            seq (ensure out.payload.valid) <|
              seq (observe out p.expect) (.done (input,out))

theorem describe_iff :
    Flow.Runs sys (describe p) w (b,y) t ↔ Computed p b y ∧ w = t := by
  rw [describe,test_step,selection,test_step,exact_args,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨listed,precise,_,_,got,tail⟩
    obtain ⟨prepare,rfl⟩ := pick_iff.mp got
    obtain ⟨_,_,calculated,rest⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨invoked,rfl⟩ := pick_iff.mp calculated
    rw [test_step,decide_eq_true_eq,test_step,seq_iff] at rest
    obtain ⟨family,valid,_,seen,done⟩ := rest
    obtain ⟨ok,rfl⟩ := observe_iff.mp seen
    cases done
    exact ⟨⟨listed,precise,prepare,invoked,family,valid,ok⟩,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨h.listed,h.exactNumbers,b,w,pick_iff.mpr ⟨h.preparation,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨y,w,pick_iff.mpr ⟨h.invoked,rfl⟩,
        test_step.mpr ⟨decide_eq_true h.correctFamily,test_step.mpr ⟨h.valid,
          seq_iff.mpr ⟨w,observe_iff.mpr ⟨h.result,rfl⟩,.done⟩⟩⟩⟩⟩

theorem described :
    TemporalWorld.Trace (describe p) w (b,y) t ↔ Computed p b y ∧ w = t :=
  TemporalWorld.trace_iff.trans describe_iff

end JsProof.Test262.TemporalSubclassComposition
