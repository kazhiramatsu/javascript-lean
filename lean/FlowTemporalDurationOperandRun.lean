import FlowTemporalDurationOperandPerform

/-!
Resolve the selected function on the original heap. Compare object identities
only for scripts that request the comparison. On every successful run fresh
allocation already entails structural separation.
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

open TemporalDurationGraphComposition (onObject object_iff)
open TemporalWorld (path_step)

theorem distinct (made : Performed r d w act x i j t) : i ≠ j := by
  cases made with
  | copy _ cloned => exact cloned.distinct
  | shift _ _ _ _ _ _ _ _ cloned _ out _ _ _ _ =>
    exact disjoint cloned.unchanged out

def observe (r : Realm) (p : TemporalDurationOperand.Program) (d : Duration)
    (x : Payload) (i j : ObjectId) : Code S Unit :=
  seq (stored r i (.duration d)) <|
    seq (stored r j x) <|
      seq (ensure (decide (p.identityCheck = true → (.object j : V) ≠ .object i))) <|
        onObject r p.call.site x j p.expected

theorem observation_iff :
    Flow.Runs sys (observe r p d x i j) w () t ↔
      Stored r w i (.duration d) ∧ Stored r w j x ∧
      (p.identityCheck = true → (.object j : V) ≠ .object i) ∧
      Observed r p.call.site w (.object x) (.object j) p.expected ∧ w = t := by
  rw [observe,seq_iff]
  constructor
  · rintro ⟨_,read,rest⟩
    obtain ⟨first,rfl⟩ := stored_iff.mp read
    obtain ⟨_,read,tail⟩ := seq_iff.mp rest
    obtain ⟨second,rfl⟩ := stored_iff.mp read
    rw [test_step,decide_eq_true_eq,object_iff] at tail
    exact ⟨first,second,tail⟩
  · rintro ⟨left,right,diff,seen,rfl⟩
    exact ⟨_,stored_iff.mpr ⟨left,rfl⟩,seq_iff.mpr ⟨_,stored_iff.mpr ⟨right,rfl⟩,
      test_step.mpr ⟨decide_eq_true diff,object_iff.mpr ⟨seen,rfl⟩⟩⟩⟩

def program (strict helper : Bool) (r : Realm) (p : TemporalDurationOperand.Program) : Code S Unit :=
  seq (ensure (decide (p.expected.helper = helper))) <|
    seq (TemporalWorld.path strict {} r.root r.fn p.call.site.target) <|
      seq (ensure (r.calls r.fn)) <|
        (pick (TemporalDurationOperand.value p.arg)).bind fun d =>
          (perform r d p.call).bind fun out => observe r p d out.1 out.2.1 out.2.2

theorem program_iff : Flow.Runs sys (program strict helper r p) w () t ↔
    Runs strict helper r p w t := by
  rw [program,test_step,decide_eq_true_eq,path_step,test_step,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨kind,found,callable,d,_,read,tail⟩
    obtain ⟨hit,rfl⟩ := pick_iff.mp read
    obtain ⟨input,valid⟩ := duration hit
    obtain ⟨⟨x,i,j⟩,_,made,observed⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨left,right,identity,seen,rfl⟩ := observation_iff.mp observed
    have performed := performed_iff.mp made
    exact ⟨kind,found,callable,d,x,i,j,input,valid,performed,left,right,
      distinct performed,identity,seen⟩
  · intro h
    obtain ⟨d,x,i,j,input,_,made,left,right,_,identity,seen⟩ := h.result
    have hit : TemporalDurationOperand.value p.arg = some d := by
      rw [TemporalDurationOperand.value,input];rfl
    exact ⟨h.harness,h.lookup,h.callable,d,_,pick_iff.mpr ⟨hit,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨(x,i,j),_,performed_iff.mpr made,
        observation_iff.mpr ⟨left,right,identity,seen,rfl⟩⟩⟩

def Executes (strict helper : Bool) (r : Realm) (p : TemporalDurationOperand.Program)
    (w t : World S) := TemporalWorld.Trace (program strict helper r p) w () t

theorem execution_iff : Executes strict helper r p w t ↔ Runs strict helper r p w t :=
  TemporalWorld.trace_iff.trans program_iff

theorem computed :
    TemporalPlans.evaluate (program strict helper r p) w = some ((),t) ↔
      Runs strict helper r p w t := TemporalPlans.computed.symm.trans execution_iff

theorem appended {A : Type} {next : Code S A} {out : A} (run : Executes strict helper r p w t) :
    TemporalWorld.Trace (seq (program strict helper r p) next) w out z ↔
      TemporalWorld.Trace next t out z := by
  rw [TemporalWorld.trace_iff,seq_iff]
  constructor
  · rintro ⟨_,first,more⟩
    cases (TemporalWorld.unique run (TemporalWorld.trace_iff.mpr first)).2
    exact TemporalWorld.trace_iff.mpr more
  · exact fun more => ⟨_,TemporalWorld.trace_iff.mp run,TemporalWorld.trace_iff.mp more⟩

end JsProof.Test262.TemporalDurationOperandComposition
