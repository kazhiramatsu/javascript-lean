import FlowTemporalAccessorObserve
import FlowTemporalAccessorBind

/-!
Interleave Temporal object operations with the const environment on one
VM. Constructor conversion, allocation, each lexical read and each getter
invocation have independent intermediate traces.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAccessorComposition
open Objects Objects.Temporal TemporalAccessor
open GeneratorMeta (V key)
open TopLevel (Env)
open TopLevel.Constants (Declared Pending Initialized)
open Projection (Scalar)
variable {S : Type} {w t u z : World S} {r : TemporalAccessor.Realm}
  {a : Row} {s : Site} {strict : Bool} {p : TemporalAccessor.Program}
  {sys : TemporalWorld.Machine S} {i : ObjectId} {v : Payload}
  {xs ys : List Row} {e f g : Env} {x : String} {k : Key} {global : Object}

open Flow.Counter
abbrev State (S : Type) := Env × World S
variable {next : Code (State S) Unit}

theorem left_step {op : Code Env Unit} :
    Trace (seq (left op) next) (e,w) () (f,t) ↔
    ∃ g, Trace op e () g ∧ Trace next (g,w) () (f,t) := by
  rw [seq_iff]
  constructor
  · rintro ⟨⟨_,_⟩,run,tail⟩
    obtain ⟨h,rfl⟩ := left_iff.mp run
    exact ⟨_,h,tail⟩
  · rintro ⟨_,h,tail⟩
    exact ⟨_,left_iff.mpr ⟨h,rfl⟩,tail⟩

theorem right_step {op : TemporalWorld.Code S Unit} :
    Trace (seq (right op) next) (e,w) () (f,t) ↔
    ∃ u, Flow.Runs TemporalWorld.system op w () u ∧ Trace next (e,u) () (f,t) := by
  rw [seq_iff]
  constructor
  · rintro ⟨⟨_,_⟩,run,tail⟩
    obtain ⟨rfl,h⟩ := right_iff.mp run
    exact ⟨_,trace_iff.mp h,tail⟩
  · rintro ⟨_,h,tail⟩
    exact ⟨_,right_iff.mpr ⟨rfl,trace_iff.mpr h⟩,tail⟩

def observe (strict : Bool) (r : TemporalAccessor.Realm) (s : Site) (a : Row)
    (i : ObjectId) (v : Payload) : Code (State S) Unit :=
  seq (left (receiver strict i a.binding)) <|
    seq (right (checkValue r s a i v)) <|
      seq (left (repeatedRead strict a i)) (right (checkType r s a i))

theorem observe_iff (live : Live r s w) (made : Made strict r s a w t i v)
    (bound : TemporalAccessor.Bind strict i a.binding e f) :
    Trace (observe strict r s a i v) (f,t) () (g,u) ↔
    Projection.read v s.field = some a.expected ∧ a.expected.Exact ∧
      Obtained r s t i a.expected ∧ Repeated r s t i a ∧ f = g ∧ t = u := by
  rw [observe,left_step]
  constructor
  · rintro ⟨_,first,tail⟩
    cases (receiver_iff bound).mp first
    obtain ⟨_,see,rest⟩ := right_step.mp tail
    obtain ⟨observed,safe,got,rfl⟩ := (check_value made live).mp see
    obtain ⟨_,later,last⟩ := left_step.mp rest
    cases (repeated_iff bound).mp later
    obtain ⟨same,fin⟩ := right_iff.mp last
    obtain ⟨again,eq⟩ := (check_type got).mp (trace_iff.mp fin)
    exact ⟨observed,safe,got,again,same,eq⟩
  · rintro ⟨observed,safe,got,again,rfl,rfl⟩
    exact ⟨_,receiver_ok bound,right_step.mpr
      ⟨_,(check_value made live).mpr ⟨observed,safe,got,rfl⟩,
       left_step.mpr ⟨_,(repeated_iff bound).mpr rfl,
         right_iff.mpr ⟨rfl,trace_iff.mpr ((check_type got).mpr ⟨again,rfl⟩)⟩⟩⟩⟩

def step (strict : Bool) (r : TemporalAccessor.Realm) (s : Site) (a : Row) :
    Code (State S) Unit :=
  (right (build strict r s a)).bind fun out =>
    seq (left (assign strict out.1 a.binding)) (observe strict r s a out.1 out.2)

theorem step_iff (live : Live r s w) :
    Trace (step strict r s a) (e,w) () (f,t) ↔ ∃ i, Step strict r s a w t e f i := by
  rw [step,Flow.Counter.bind_iff]
  constructor
  · rintro ⟨⟨i,v⟩,⟨_,u⟩,made,body⟩
    obtain ⟨rfl,started⟩ := right_iff.mp made
    have ready := build_iff.mp (trace_iff.mp started)
    obtain ⟨_,init,obs⟩ := left_step.mp body
    have bound := bind_iff.mp init
    obtain ⟨seen,safe,got,again,rfl,rfl⟩ := (observe_iff live ready bound).mp obs
    exact ⟨_,ready.site,ready.resolved,
      ⟨_,ready.converted,ready.create,ready.fresh,seen⟩,bound,got,safe,again⟩
  · rintro ⟨i,run⟩
    obtain ⟨v,c,created,fresh,seen⟩ := run.allocated
    have made : Made strict r s a w t i v := ⟨run.site,run.resolved,c,created,fresh⟩
    exact ⟨(i,v),(e,t),right_iff.mpr ⟨rfl,trace_iff.mpr (build_iff.mpr made)⟩,
      left_step.mpr ⟨_,bind_iff.mpr run.binding,(observe_iff live made run.binding).mpr
        ⟨seen,run.exact,run.value,run.repeated,rfl,rfl⟩⟩⟩

end JsProof.Test262.TemporalAccessorComposition
