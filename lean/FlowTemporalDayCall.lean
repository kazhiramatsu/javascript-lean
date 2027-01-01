import FlowTemporalDayResult

/-!
Check the receiver, obtain the method, build the field object,
test the brand and inspect the policy. The original relation requires
the options object to be present even when the call omits it. In that
case the plan checks its shape without reading the overflow property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDayComposition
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
open TemporalDay (Dates Statement Trial Extension)
variable {d : Dates} {ctx : TemporalDay.Program} {x : Trial} {xs ys : List Statement}
  {name : String}

open TemporalWith (receiver receiver_iff gate gate_iff option option_iff bagWorld)

def step (r : TemporalMerge.Realm) (p : Params) (id opt : ObjectId)
    (v : DateValue) (x : Trial) : Plan S :=
  capture fun w a =>
    after (receiver r p v id (choose fun j =>
      seq (prepare r.base (TemporalMerge.property x.edit.fields) j)
        (gate p id (x.args j opt) (option r opt x.reject (result r p id v x)))))
      (fun t b => Extension w a t b)

theorem step_iff :
    Pass (step r p id opt v x) w a t b ↔ TemporalDay.Step r p v id opt w a x t b := by
  rw [step,capture_iff,after_iff,receiver_iff,choose_iff]
  constructor
  · rintro ⟨⟨slot,lookup,j,run⟩,kept⟩
    obtain ⟨u,l,make,call⟩ := seq_iff.mp run
    obtain ⟨bag,rfl⟩ := prepare_iff.mp make
    rw [gate_iff,option_iff,result_iff] at call
    exact ⟨slot,lookup,⟨j,u,bag,call.2.1,call.1,call.2.2⟩,kept⟩
  · rintro ⟨slot,lookup,⟨j,u,bag,policy,enter,ran⟩,kept⟩
    exact ⟨⟨slot,lookup,j,seq_iff.mpr ⟨u,a,prepare_iff.mpr ⟨bag,rfl⟩,
      gate_iff.mpr ⟨enter,option_iff.mpr ⟨policy,result_iff.mpr ran⟩⟩⟩⟩,kept⟩

def invoke (r : TemporalMerge.Realm) (p : Params) (v : DateValue) (x : Trial)
    (w : World S) (a : Calendars) : Option (World S × Calendars) :=
  response r p v x (bagWorld r (TemporalMerge.property x.edit.fields) w) a

theorem invoke_image (ok : Pass (step r p id opt v x) w a t b) :
    invoke r p v x w a = some (t,b) := by
  obtain ⟨_,u,bag,_,_,run⟩ := (step_iff.mp ok).arguments
  have eq := bag.made.2.2
  subst u
  exact response_image (result_iff.mpr run)

theorem deterministic (first : Pass (step r p id opt v x) w a t b)
    (other : Pass (step r p id opt v x) w a u l) : t = u ∧ b = l :=
  Prod.mk.inj (Option.some.inj ((invoke_image first).symm.trans (invoke_image other)))

end JsProof.Test262.TemporalDayComposition
