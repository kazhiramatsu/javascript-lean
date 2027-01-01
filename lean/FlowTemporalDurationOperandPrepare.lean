import FlowTemporalDurationGraphConversion

/-!
A shift constructs the receiver before allocating the argument. Method lookup
and entry inspect the receiver after that allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationOperandComposition
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (key V)
open TemporalInvalid (Realm Site)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open TemporalShiftSeriesComposition (make make_iff stored stored_iff verify verify_iff Frame
  combine stationary allocation_frame)
variable {S : Type} {sys : Machine S} {r : Realm} {s : Site} {w t u z h : World S}
  {f : Family} {i j a b : ObjectId} {x y : Payload} {d : Duration} {value : V}
  {strict helper sub first : Bool} {text : Text} {n : Int} {name : String}
open TemporalDurationString (Make Stored Ambient Expect Observed Converted)
open TemporalDurationOperand
variable {act : Action} {p : TemporalDurationOperand.Program}

open TemporalInvalidComposition (member gate member_step gate_step)
variable {input : Input}

def prepare (r : Realm) (d : Duration) (input : Input) :
    Code S (Payload × ObjectId × ObjectId) :=
  (pick input.evaluate).bind fun x => (make r x).bind fun a =>
    (make r (.duration d)).bind fun i =>
      seq (ensure (decide (a ≠ i))) <| seq (stored r a x) (.done (x,a,i))

structure Prepared (r : Realm) (d : Duration) (input : Input) (x : Payload)
    (a i : ObjectId) (w u : World S) : Prop where
  eval : input.evaluate = some x
  valid : input.Valid x
  allocated : ∃ v, Make r w x a v ∧ Make r v (.duration d) i u
  distinct : a ≠ i
  stored : Stored r u a x

theorem prepare_iff : Flow.Runs sys (prepare r d input) w (x,a,i) u ↔
    Prepared r d input x a i w u := by
  rw [prepare,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,_,read,rest⟩
    obtain ⟨eq,rfl⟩ := pick_iff.mp read
    obtain ⟨_,_,first,rest⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨_,_,second,rest⟩ := Flow.Runs.bind_iff.mp rest
    rw [test_step,decide_eq_true_eq,seq_iff] at rest
    obtain ⟨fresh,_,hold,done⟩ := rest
    obtain ⟨obj,rfl⟩ := stored_iff.mp hold
    cases done
    exact ⟨eq,TemporalConstruct.valid eq,⟨_,make_iff.mp first,make_iff.mp second⟩,fresh,obj⟩
  · intro h
    obtain ⟨_,first,second⟩ := h.allocated
    exact ⟨_,_,pick_iff.mpr ⟨h.eval,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨_,_,make_iff.mpr first,
        Flow.Runs.bind_iff.mpr ⟨_,_,make_iff.mpr second,test_step.mpr
          ⟨decide_eq_true h.distinct,seq_iff.mpr ⟨_,stored_iff.mpr ⟨h.stored,rfl⟩,.done⟩⟩⟩⟩⟩

def dispatch (r : Realm) (s : Site) (a i : ObjectId) : Code S Unit :=
  seq (member r s a) (gate s a [.object i])

theorem dispatch_iff : Flow.Runs sys (dispatch r s a i) w () t ↔
    TemporalInvalid.MemberLookup r s w a ∧ TemporalInvalid.Enters s w a [.object i] ∧ w = t := by
  rw [dispatch,member_step,TemporalInvalidComposition.gate_iff]

end JsProof.Test262.TemporalDurationOperandComposition
