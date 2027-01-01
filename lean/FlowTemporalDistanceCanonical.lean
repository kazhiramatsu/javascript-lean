import FlowTemporalDistanceAllocation
import FlowTemporalDistanceCompute

/-!
Canonical distance invocation. Neither an intermediate output nor a
candidate execution is supplied. Given valid bindings and a successful
symbolic trace, reconstruct a concrete passing VM trace and the exact
state produced by the allocation function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistanceComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalDistance (Action)
variable {xs ys : List Action} {x : Call}

open TemporalDay (Extension)
variable {start : Store}

def perform (strict : Bool) (r : Host) (c : Context) (e : Env) (x : Call) (start : Store)
    (w : World S) (a : Calendars) : Option (World S × Calendars) := do
  let v ← TemporalMove.left c start x.first
  let (_,u,l) ← operand strict r c e x.first v w a
  let z ← TemporalMove.left c start x.second
  let (_,m,h) ← operand strict r c e x.second z u l
  let d ← TemporalDistance.evaluate c v z x
  output r c x z d m h

theorem perform_exact (strict : Bool) (live : TemporalDistance.Live r c.p w)
    (ready : TemporalMove.State r.prior c start e w a)
    (ok : TemporalDistance.compute c start x = some d) :
    ∃ t b, perform strict r c e x start w a = some (t,b) ∧
      Pass (invoke strict r c e x d) w a t b ∧ Extension w a t b := by
  unfold TemporalDistance.compute at ok
  obtain ⟨v,one,ok⟩ := Shift.unpack ok
  obtain ⟨z,two,ok⟩ := Shift.unpack ok
  obtain ⟨i,u,l,first,va,slot,wu⟩ := TemporalMove.receiver strict ready one
  have after := live.keep wu.kept
  obtain ⟨j,m,h,second,vb,other,um⟩ := TemporalMove.receiver strict (ready.extend wu) two
  obtain ⟨t,b,result,mt⟩ := TemporalDistance.returns (after.keep um.kept) (um.slots slot) other va vb ok
  refine ⟨t,b,?_,?_,wu.trans (um.trans mt)⟩
  · unfold perform
    rw [one]
    refine Assign.bind_some_iff.mpr ⟨_,rfl,?_⟩
    refine Assign.bind_some_iff.mpr ⟨_,operand_exact first,?_⟩
    refine Assign.bind_some_iff.mpr ⟨_,two,?_⟩
    refine Assign.bind_some_iff.mpr ⟨_,operand_exact second,?_⟩
    exact Assign.bind_some_iff.mpr ⟨_,ok,output_exact result⟩
  · rw [invoke,choose_iff]
    refine ⟨i,choose_iff.mpr ⟨v,seq_iff.mpr ⟨u,l,receiver_iff.mpr first,?_⟩⟩⟩
    rw [before_iff,resolve_iff,before_iff,probe_iff,choose_iff]
    refine ⟨slot,after.resolved strict _,(after.operation _).2,?_,j,
      choose_iff.mpr ⟨z,seq_iff.mpr ⟨m,h,receiver_iff.mpr second,
        TemporalMatrixComposition.invoke_iff.mpr result⟩⟩⟩
    intro fn
    obtain ⟨o,node,own⟩ := (after.operation c.sub).1
    exact ⟨_,Search.parent slot.node rfl rfl (.own node own),Objects.Read.data⟩

theorem perform_trace (live : TemporalDistance.Live r c.p w)
    (ready : TemporalMove.State r.prior c start e w a)
    (ok : TemporalPlans.Trace (compute c x) start d start)
    (image : perform strict r c e x start w a = some (t,b)) :
    Pass (invoke strict r c e x d) w a t b ∧ Extension w a t b ∧
      TemporalDistance.Invoked strict r c e w a x d t b := by
  obtain ⟨u,l,eq,ran,kept⟩ := perform_exact strict live ready
    (compute_ok.mp (TemporalPlans.trace_iff.mp ok)).1
  rw [image] at eq
  cases eq
  exact ⟨ran,kept,invoke_iff.mp ran⟩

end JsProof.Test262.TemporalDistanceComposition
