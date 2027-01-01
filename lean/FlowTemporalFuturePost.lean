import FlowTemporalFutureCalendar

/-!
Replaying all trial shapes has an exact allocation cost. It is independent
of the host's calendar set and preserves every earlier object's slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFutureComposition
open Objects Objects.Temporal TemporalFuture
open TemporalInvalid (Realm Ready)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalFuture.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}
variable {trial : Trial} {item : Argument} {first : Bool} {op : TemporalFuture.Op}
   {l d : List Literal} {field : Bool} {trials : List Trial} {xs : List Text}


def cost : List Trial → Nat
  | [] => 0
  | trial::rest => count trial + cost rest

theorem cost_append {ys : List Trial} : cost (trials ++ ys) = cost trials + cost ys := by
  induction trials with
  | nil => rw [List.nil_append,cost,Nat.zero_add]
  | cons x xs ih => rw [List.cons_append,cost,ih,cost,Nat.add_assoc]

theorem sequence_growth (h : TemporalInfinity.Series (Call strict env r p i x)
    (fun _ _ _ => True) w k trials t) : Growth w t (cost trials) 0 := by
  induction h with
  | done => exact unchanged _
  | next _ one _ ih => exact add (invoke_growth one) ih

theorem body_growth (h : Body strict env r p i x w t) :
    Growth w t (cost p.trials) 0 := sequence_growth h

theorem loop_growth (h : Walk (Body strict env r p i) j n w k xs t) :
    Growth w t (cost p.trials * xs.length) 0 := by
  induction h with
  | done => exact unchanged _
  | next _ _ _ row _ ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact add (body_growth row) ih

def allocations (p : TemporalFuture.Program) :=
  1 + (if p.binding.isSome then 1 else 0) + cost p.trials * calendars.length

theorem post (h : Executed strict env r p w t) : Growth w t (allocations p) 0 := by
  obtain ⟨_,_,_,_,made,entered,_,loop,_⟩ := h
  exact add (add (array_growth made) (setup_growth entered)) (loop_growth loop)

end JsProof.Test262.TemporalFutureComposition
