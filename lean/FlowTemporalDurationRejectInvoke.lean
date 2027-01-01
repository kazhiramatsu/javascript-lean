import FlowTemporalDurationRejectArguments
import FlowTemporalInvalidThrow

/-!
Failure classification is followed by the construction of an error in
the invoking realm and an inherited constructor read. The expectation
is consulted after the thrown object has been observed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRejectComposition
open Objects Objects.Temporal TemporalDurationReject
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z m : World S} {r : Realm} {e : TypeErrorInfo}
  {i j fn : ObjectId} {strict : Bool} {f : Fault} {c : TemporalDurationReject.Call}
  {xs ys : Fields} {ks : List Part} {k : Part} {x : V} {v : Option Scalar} {d : Duration}
  {a : Shape} {arg : Argument} {opt : Option Text} {p : TemporalDurationReject.Program}

open TemporalInvalidComposition (member member_step gate gate_step catchRange catch_iff)
open TemporalWorld (path path_step)
variable {q : Assertion}

def failed (r : Realm) (e : TypeErrorInfo) (c : TemporalDurationReject.Call)
    (i : ObjectId) (x : V) (expected : Fault) : Code S Unit :=
  (diagnose c i x).bind fun fault =>
    seq (catchRange (TemporalTypes.errors r e fault)) (ensure (decide (fault = expected)))

theorem failed_iff : Runs sys (failed r e c i x f) w () t ↔
    Failure w c i x f ∧ TemporalTypes.Caught r e w t f := by
  rw [failed,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,actual,inspected⟩
    obtain ⟨bad,rfl⟩ := diagnose_iff.mp actual
    obtain ⟨_,caught,test⟩ := seq_iff.mp inspected
    obtain ⟨same,rfl⟩ := ensure_iff.mp test
    cases of_decide_eq_true same
    exact ⟨bad,catch_iff.mp caught⟩
  · rintro ⟨bad,caught⟩
    exact ⟨f,_,diagnose_iff.mpr ⟨bad,rfl⟩,seq_iff.mpr
      ⟨_,catch_iff.mpr caught,ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩⟩⟩

def invoke (strict : Bool) (r : Realm) (e : TypeErrorInfo) (c : TemporalDurationReject.Call)
    (i : ObjectId) (x : V) (opt : Option Text) (expected : Fault) : Code S Unit :=
  seq (path strict {} r.root r.fn c.site.target) <|
  seq (ensure (r.calls r.fn)) <| seq (member r c.site i) <|
    (optionsAt r x opt).bind fun args => seq (gate c.site i args) (failed r e c i x expected)

theorem invoke_iff : Runs sys (invoke strict r e c i x opt f) w () t ↔
    Invoke strict r e c i x opt f w t := by
  rw [invoke,path_step,test_step,member_step,Runs.bind_iff]
  constructor
  · rintro ⟨path,callable,found,_,_,args,more⟩
    obtain ⟨entered,after⟩ := gate_step.mp more
    exact ⟨path,callable,found,_,_,options_iff.mp args,entered,failed_iff.mp after⟩
  · rintro ⟨path,callable,found,_,_,args,entered,bad,caught⟩
    exact ⟨path,callable,found,_,_,options_iff.mpr args,gate_step.mpr
      ⟨entered,failed_iff.mpr ⟨bad,caught⟩⟩⟩

theorem invoke_frame (h : Invoke strict r e c i x opt f w t) :
    w.extendsHeap t ∧ t.symbol = w.symbol := by
  obtain ⟨_,_,args,_,_,_,raised,_⟩ := h.called
  unfold TemporalInvalid.raiseRange at raised
  cases raised
  exact ⟨World.append (options_frame args).1 (World.push_preserves _ _ _),(options_frame args).2⟩

def direct (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (c : TemporalDurationReject.Call) (i : ObjectId) (opt : Option Text) (q : Assertion) :
    Code S Unit :=
  seq (member r c.site i) <| (argument r fn q.arg).bind fun x => invoke strict r e c i x opt q.fault

theorem direct_iff : Runs sys (direct strict r e fn c i opt q) w () t ↔
    Direct strict r e fn c i opt q w t := by
  rw [direct,member_step,Runs.bind_iff,Direct]
  exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr argument_iff invoke_iff

theorem direct_frame (h : Direct strict r e fn c i opt q w t) :
    w.extendsHeap t ∧ t.symbol = (if symbolic q.arg then w.symbol+1 else w.symbol) := by
  obtain ⟨_,_,_,get,called⟩ := h
  obtain ⟨ext,sym⟩ := argument_frame get
  obtain ⟨more,after⟩ := invoke_frame called
  exact ⟨World.append ext more,after.trans sym⟩

end JsProof.Test262.TemporalDurationRejectComposition
