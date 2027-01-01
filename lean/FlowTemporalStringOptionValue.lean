import FlowTemporalStringOptionWalk
import FlowTemporalStringOptionSetup

/-!
Emit an actual value. Fresh Temporal results pass through both the
allocation and the slot lookup. Integer emission checks exactness
rather than substituting a sufficient safe-integer test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOptionComposition
open Objects Objects.Temporal Objects.Temporal.CoerceOption TemporalStringOption
open Objects.Temporal.Options (Step Field ascii)
open TemporalInvalid (Realm Live)
open TemporalTypes (TypeErrorInfo Global)
open TemporalRound (Held Created Converted Point)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff allocate allocate_iff)
open TemporalInvalidComposition (test_step)
open Values (Text)
open Rounding (Mode)
variable {p : TemporalStringOption.Program} {a b : Point} {out : TemporalStringOption.Output}
  {arg : Option Point} {m : Mode} {u : Text} {args actual : List V} {x : V}
  {S : Type} {sys : Machine S} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId}
  {w t v z y : World S} {strict : Bool} {s : Sample} {f : Family}

open TemporalDeltaComposition (spawn spawn_iff stored stored_iff spawned)
open TemporalAccessorComposition (precise precise_iff)

def result (r : Realm) : TemporalStringOption.Output → Code S V
  | .point a => (spawn r a).bind fun i => seq (stored i a.payload) (.done (.object i))
  | .text value => seq (ensure (Strings.allowed value)) (.done (.primitive (.text value)))
  | .integer n => seq (ensure (precise (.integer n))) (.done (.primitive (.number (.ofInt n))))

theorem result_iff :
    Flow.Runs sys (result r out) w x t ↔ Emitted r w out x t := by
  constructor
  · intro run
    cases out with
    | point a =>
      obtain ⟨_,_,new,rest⟩ := Flow.Runs.bind_iff.mp run
      obtain ⟨_,read,done⟩ := seq_iff.mp rest
      obtain ⟨slot,rfl⟩ := stored_iff.mp read
      cases done
      exact .point (spawn_iff.mp new) slot
    | text =>
      obtain ⟨valid,done⟩ := test_step.mp run
      cases done
      exact .text valid
    | integer =>
      obtain ⟨valid,done⟩ := test_step.mp run
      cases done
      exact .integer (precise_iff.mp valid)
  · intro reply
    cases reply with
    | point made slot =>
      exact Flow.Runs.bind_iff.mpr ⟨_,_,spawn_iff.mpr made,
        seq_iff.mpr ⟨_,stored_iff.mpr ⟨slot,rfl⟩,.done⟩⟩
    | text valid => exact test_step.mpr ⟨valid,.done⟩
    | integer valid => exact test_step.mpr ⟨precise_iff.mpr valid,.done⟩

theorem emitted_frame (ok : Emitted r w out x t) :
    w.extendsHeap t ∧ t.symbol = w.symbol := by
  cases ok with
  | point made _ =>
    exact ⟨(TemporalDeltaComposition.after_create made).1,(spawned made).2.2⟩
  | text | integer => exact ⟨World.unchanged _,rfl⟩

def report (r : Realm) (p : TemporalStringOption.Program)
    (out : TemporalStringOption.Output) (events : List CoerceOption.Event) : Code S Unit :=
  (result r out).bind fun _ =>
    ensure (decide (events.map (diagnostic p.bag.field) = expected p.bag.field))

theorem report_iff {events : List CoerceOption.Event} :
    Flow.Runs sys (report r p out events) w () t ↔
      (∃ x, Emitted r w out x t) ∧ events.map (diagnostic p.bag.field) = expected p.bag.field := by
  rw [report,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,emit,compare⟩
    obtain ⟨ok,rfl⟩ := ensure_iff.mp compare
    exact ⟨⟨_,result_iff.mp emit⟩,of_decide_eq_true ok⟩
  · rintro ⟨⟨_,h⟩,same⟩
    exact ⟨_,_,result_iff.mpr h,ensure_iff.mpr ⟨decide_eq_true same,rfl⟩⟩

end JsProof.Test262.TemporalStringOptionComposition
