import FlowTemporalTypesOperands
import FlowTemporalTypesStop
import FlowTemporalPath

/-!
Resolve each callable before any arguments are evaluated. Check the
receiver with the actual argument list, including the distinction
between omitted and explicitly undefined. Conversion and exception
allocation follow entry. This equivalence requires no admissibility
assumption on the incoming heap or the expected outcome.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTypesComposition
open Objects Objects.Temporal TemporalWorld TemporalTypes
open TemporalInvalid (Site Realm Ready)
open GeneratorMeta (V key ascii)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u v z : World S}
  {r : TemporalInvalid.Realm} {s : Site} {e : TypeErrorInfo} {strict present : Bool}
  {p : TemporalTypes.Program} {x : V} {i j : ObjectId} {a : Attempt}
  {form : Form} {out : Stage} {args : List V} {xs ys : Bag}

open TemporalInvalidComposition (member gate gate_iff test_step)

def proto (s : Site) (op : Code S Unit) : Code S Unit :=
  if s.op.proto then op else .done ()

theorem proto_iff {P : Prop} {op : Code S Unit}
    (ok : ∀ {u}, Runs sys op w () u ↔ P ∧ w = u) :
    Runs sys (proto s op) w () t ↔ (s.op.proto = true → P) ∧ w = t := by
  rw [proto]
  cases s.op.proto with
  | true => exact ok.trans (and_congr_left' ⟨fun p _ => p,fun f => f rfl⟩)
  | false =>
    constructor
    · intro run; cases run; exact ⟨fun no => (by cases no),rfl⟩
    · rintro ⟨_,rfl⟩; exact .done

def enterArgs (s : Site) (i : ObjectId) (present : Bool) (x : V) (args : List V) : Code S Unit :=
  seq (ensure (decide (present = false → x = .undef)))
    (proto s (gate s i (args ++ supplied present x)))

theorem enter_iff : Runs sys (enterArgs s i present x args) u () t ↔
    (present = false → x = .undef) ∧
      (s.op.proto = true → TemporalInvalid.Enters s u i (args ++ supplied present x)) ∧
      u = t := by
  rw [enterArgs,test_step,decide_eq_true_iff,proto_iff gate_iff]

def attempt (strict present : Bool) (r : TemporalInvalid.Realm) (e : TypeErrorInfo)
    (s : Site) (i : ObjectId) (x : V) (a : Attempt) : Code S Unit :=
  seq (path strict {} r.root r.fn s.target) (seq (ensure (r.calls r.fn))
    (seq (proto s (member r s i)) ((arguments r a.input).bind fun vs =>
      seq (enterArgs s i present x vs) ((conversion r s a.input vs).bind
        (caughtAs r e s x a.fault)))))

theorem attempt_iff :
    Runs sys (attempt strict present r e s i x a) w () t ↔ Invoke strict present r e s i a x w t := by
  rw [attempt,path_step,test_step,seq_iff]
  constructor
  · rintro ⟨resolved,callable,_,check,rest⟩
    obtain ⟨seen,rfl⟩ := (proto_iff checkAt_iff).mp check
    obtain ⟨args,u,eval,more⟩ := Runs.bind_iff.mp rest
    obtain ⟨_,entry,last⟩ := seq_iff.mp more
    obtain ⟨omitted,entered,rfl⟩ := enter_iff.mp entry
    obtain ⟨out,v,converted,done⟩ := Runs.bind_iff.mp last
    obtain ⟨fault,final⟩ := caught_iff.mp done
    exact ⟨u,v,args,out,resolved,callable,seen,(conversion_iff eval).mp converted,
      entered,omitted,fault,final⟩
  · rintro ⟨u,v,args,out,call⟩
    have eval := expressed (sys := sys) call.evaluated
    exact ⟨call.resolves,call.callable,_,(proto_iff checkAt_iff).mpr ⟨call.member,rfl⟩,
      Runs.bind_iff.mpr ⟨_,_,eval,seq_iff.mpr ⟨_,enter_iff.mpr ⟨call.argument,call.entered,rfl⟩,
        Runs.bind_iff.mpr ⟨_,_,(conversion_iff eval).mpr call.evaluated,
          caught_iff.mpr ⟨call.stop,call.caught⟩⟩⟩⟩⟩

theorem attempt_trace :
    Trace (attempt strict present r e s i x a) w () t ↔ Invoke strict present r e s i a x w t :=
  trace_iff.trans attempt_iff

theorem omitted_value (run : Trace (attempt strict false r e s i x a) w () t) : x = .undef := by
  obtain ⟨_,_,_,_,call⟩ := attempt_trace.mp run
  exact call.argument rfl

end JsProof.Test262.TemporalTypesComposition
