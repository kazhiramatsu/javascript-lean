import FlowTemporalYearExpected

/-!
One assertion consumes the actual getter result before evaluating the
expected expression on the same heap. The two calendar-field choices,
all globals and all array callbacks agree on every intermediate witness.
A single closed plan can be projected for each implementation choice.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalYearComposition
open Objects Objects.Temporal Objects.Temporal.CalendarYear TemporalWorld
open TemporalYear
open GeneratorMeta (key str V ascii)
open Flow (Runs)
open TopLevel (Env)
variable {S : Type} {sys : Machine S} {w t u : World S} {o : Object}
  {p : TemporalYear.Program} {r : TemporalYear.Realm} {strict era : Bool}
  {ref : Option ObjectId} {y i j n : Nat} {a b : CalendarYear.Answer}
  {e f : Env}

def agrees : CalendarYear.Answer → CalendarYear.Answer → Bool
  | .num m,.num n => (Values.Number.ofNat m).sameValue (.ofNat n)
  | .flag x,.flag y => decide (x = y)
  | _,_ => false

theorem agrees_iff : agrees a b = true ↔ Same (value a) (value b) := by
  cases a <;> cases b
  all_goals first | exact Iff.rfl | rw [agrees,decide_eq_true_eq]; exact Iff.rfl |
    exact ⟨fun h => (by cases h),fun bad => False.elim bad⟩

def Matches (strict : Bool) (r : TemporalYear.Realm) (p : TemporalYear.Program)
    (ref : Option ObjectId) (y : Nat) (w t : World S) : Prop :=
  Series.Starts p.calendar p.kind y (PayloadAt p y) ∧
  ∃ i a b, (∀ era, Trace (factory strict r p y era) w i t) ∧
    (∀ o, Trace (binding strict o "date" i) t () t) ∧
    Trace (actual r p y i) t a t ∧ Predicts r t ref y p.expected b ∧
    Trace (ensure (agrees a b)) t () t

theorem body_iff :
    Matches strict r p ref y w t ↔ TemporalYear.Body strict r p ref y w t := by
  constructor
  · rintro ⟨first,i,a,b,ctor,localDate,got,rhs,same⟩
    have obj := creation_iff.mpr ⟨first,ctor⟩
    exact ⟨i,a,b,obj,(binding_iff.mp (trace_iff.mp (localDate {}))).1,
      ((actual_iff obj).mp got).1,expected_iff.mp rhs,
      agrees_iff.mp (ensure_iff.mp (trace_iff.mp same)).1,obj.preserved⟩
  · rintro ⟨i,a,b,obj,localDate,got,rhs,same,_⟩
    exact ⟨obj.first,i,a,b,(creation_iff.mp obj).2,
      fun _ => trace_iff.mpr (binding_iff.mpr ⟨localDate,rfl⟩),
      (actual_iff obj).mpr ⟨got,rfl⟩,expected_iff.mpr rhs,
      trace_iff.mpr (ensure_iff.mpr ⟨agrees_iff.mpr same,rfl⟩)⟩

def body (strict : Bool) (r : TemporalYear.Realm) (p : TemporalYear.Program)
    (ref : Option ObjectId) (era : Bool) (o : Object) (call : Calls S) (y : Nat) : Code S Unit :=
  (factory strict r p y era).bind fun i =>
    seq (binding strict o "date" i) <|
      (actual r p y i).bind fun a =>
        (expected r call ref y p.expected).bind fun b => ensure (agrees a b.1)

theorem project (era : Bool) (o : Object) (call : Calls S)
    (step : Matches strict r p ref y w t) :
    Trace (body strict r p ref era o call y) w () t := by
  obtain ⟨_,i,a,b,ctor,localDate,got,⟨choice,rhs⟩,same⟩ := step
  apply bind_iff.mpr
  refine ⟨i,t,ctor era,trace_iff.mpr (seq_iff.mpr ⟨t,trace_iff.mp (localDate o),?_⟩)⟩
  exact Runs.bind (trace_iff.mp got) (Runs.bind (trace_iff.mp (rhs call)) (trace_iff.mp same))

theorem keeps (step : Matches strict r p ref y w t) : w.extendsHeap t := by
  obtain ⟨_,_,_,_,_,_,_,_,more⟩ := body_iff.mp step
  exact more

end JsProof.Test262.TemporalYearComposition
