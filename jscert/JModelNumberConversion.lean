import Test262NumberFormat
import FlowClassToPrimitiveExotic
import FlowClassLinearGuard
import FlowLinearGuard

/-!
ToPrimitive, including its exotic method, is an actual subprogram.
A conversion that throws keeps the effects of its last invocation. The
receiver check and the undefined case can discard an arbitrary handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.NumberMethod
open Test262 Test262.NumberFormat Values
open ObjectBox (World State Brand put)
open GeneratorMeta (V key flag num)
open AssignmentProperty (Layout)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching insisting require require_iff)
variable {h t u z : World} {self param : V} {x : Option Number} {m : Method}
  {out : Reply} {converted : ConvertedValue} {arg : Argument} {req : Request}
  {cls : Option Layout} {cmd : NumberFormat.Command} {xs ys cs : List NumberFormat.Command}
abbrev Handler := Flow.Coercion.Methods State Empty Empty

def hooks : Handler := Flow.Coercion.methods operations

theorem hooks_ok : Flow.Coercion.Models machine hooks operations :=
  Flow.Coercion.models machine operations

def convert (ops : Handler) (v : V) : Code World ConvertedValue :=
  (Flow.Coercion.run ops 11 (some .number) v).bind fun r => fetch (conclusion r) .done

theorem converted_iff {ops : Handler} (model : Flow.Coercion.Models machine ops operations) :
    Runs machine (convert ops param) h converted t ↔ Coerced h param converted t := by
  rw [convert,Runs.bind_iff]
  constructor
  · rintro ⟨r,_,first,thenRun⟩
    obtain ⟨_,hit,rest⟩ := fetching.mp thenRun
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp rest
    exact ⟨r,(Flow.Coercion.converts model).mp first,hit⟩
  · rintro ⟨r,first,hit⟩
    exact ⟨r,t,(Flow.Coercion.converts model).mpr first,fetching.mpr ⟨_,hit,.done⟩⟩

def argument (x : Option Number) (v : V) (convertNow : Code World ConvertedValue) :
    Code World Argument :=
  if x = none ∨ v = .undef then .done .omitted
  else convertNow.bind fun n => .done (.supplied (some n))

theorem skip (denied : x = none ∨ param = .undef) (k : Code World ConvertedValue) :
    argument x param k = .done .omitted := by rw [argument,ite_eq_left denied]

theorem argument_iff {ops : Handler} (model : Flow.Coercion.Models machine ops operations) :
    Runs machine (argument x param (convert ops param)) h arg t ↔ Prepared h x param arg t := by
  constructor
  · intro ran
    by_cases skipNow : x = none ∨ param = .undef
    · rw [skip skipNow,Runs.done_iff] at ran
      obtain ⟨rfl,rfl⟩ := ran
      exact .skipped skipNow
    · rw [argument,ite_eq_right skipNow,Runs.bind_iff] at ran
      obtain ⟨_,_,call,rest⟩ := ran
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp rest
      exact .needed (fun e => skipNow (.inl e)) (fun e => skipNow (.inr e))
        ((converted_iff model).mp call)
  · intro ok
    cases ok with
    | skipped why => rw [skip why]; exact .done
    | needed recv given run =>
      rw [argument,ite_eq_right (fun e => e.elim recv given),Runs.bind_iff]
      exact ⟨_,_,(converted_iff model).mpr run,.done⟩

end JsProof.JSCert.Registered.NumberMethod
