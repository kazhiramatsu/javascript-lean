import FlowTemporalMergeResult

/-!
Call Temporal.with for each trial on the same original receiver.
A successful step preserves the readiness of that receiver and its
options even after allocating an error and checking the catch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMergeComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalMerge (Trial Ready)
variable {ctx : TemporalMerge.Program} {x : Trial} {xs ys : List Trial}
  {name : String}

open TemporalWith (receiver receiver_iff gate gate_iff bagWorld)

def step (r : TemporalMerge.Realm) (p : Params) (id opt : ObjectId)
    (v : DateValue) (x : Trial) : Plan S :=
  capture fun w _ =>
    after (receiver r p v id (choose fun j =>
      seq (prepare r.base (TemporalMerge.property x.extra) j)
        (gate p id (x.args j opt) (result r p id opt v x))))
      (fun t b => w.extendsHeap t ∧ Ready r p v id opt t b)

theorem step_iff :
    Pass (step r p id opt v x) w a t b ↔ TemporalMerge.Step r p v id opt w a x t b := by
  rw [step,capture_iff,after_iff,receiver_iff,choose_iff]
  constructor
  · rintro ⟨⟨slot,lookup,j,run⟩,kept,original⟩
    obtain ⟨u,l,make,call⟩ := seq_iff.mp run
    obtain ⟨bag,rfl⟩ := prepare_iff.mp make
    rw [gate_iff,result_iff] at call
    exact ⟨slot,lookup,⟨j,u,bag,call⟩,kept,original⟩
  · rintro ⟨slot,lookup,⟨j,u,bag,enter,ran⟩,kept,original⟩
    exact ⟨⟨slot,lookup,j,seq_iff.mpr ⟨u,a,prepare_iff.mpr ⟨bag,rfl⟩,
      gate_iff.mpr ⟨enter,result_iff.mpr ran⟩⟩⟩,kept,original⟩

def invoke (r : TemporalMerge.Realm) (p : Params) (v : DateValue) (x : Trial)
    (w : World S) (a : Calendars) : Option (World S × Calendars) :=
  response r p v x.extra (bagWorld r (TemporalMerge.property x.extra) w) a

theorem invoke_image (ok : Pass (step r p id opt v x) w a t b) :
    invoke r p v x w a = some (t,b) := by
  obtain ⟨_,u,bag,_,run⟩ := (step_iff.mp ok).arguments
  have eq := bag.made.2.2
  subst u
  exact response_image (result_iff.mpr run)

end JsProof.Test262.TemporalMergeComposition
