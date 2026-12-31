import Test262TemporalShiftEdgeSource

/-!
Ensure every assertion is a calendar failure with the actual signed duration. In a second call the negation in JavaScript precedes any sign change performed by subtract.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftEdge
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DayEdge (Receiver Local locate Located located)
open Objects.Temporal.ShiftEdge (Failed fails failed)
open TemporalDayEdge (Expr Evaluates evaluated point pointValid)
open TemporalLex (take Reader word string arrow)
open TemporalDefault (Amount)
open TemporalMonthOverflow (signed)
open TemporalTypes (negateDuration)
open GeneratorMeta (key ascii V)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Ready)
open TemporalShiftError (Env site)
open TemporalStringPrecision (Bound bound)
variable {S : Type} {w u t z m : World S} {e : Env} {r : Realm} {b b' : Binding}
  {i j k h n fn : ObjectId} {a : Args} {d : Duration} {strict sub : Bool}
  {x : Receiver} {p : Local} {src : Origin} {q : Program}

def second (a : Args) (sub : Bool) (d : Duration) : Option Binding → Bool
  | none => true
  | some other =>
    match a with
    | .bound _ _ false => (negateDuration d).valid &&
        tryShift other false (signed sub (negateDuration d))
    | _ => false

inductive More (sub : Bool) (d : Duration) : Args → Option Binding → Prop where
  | stop (a : Args) : More sub d a none
  | another {name v other} : (negateDuration d).valid = true →
      Checked other false (signed sub (negateDuration d)) →
      More sub d (.bound name v false) (some other)

theorem next {other : Option Binding} (ok : second a sub d other = true) :
    More sub d a other := by
  cases other with
  | none => exact .stop _
  | some other =>
    cases a with
    | inlineFields => cases ok
    | bound _ _ reject =>
      cases reject with
      | true => cases ok
      | false =>
        obtain ⟨neg,bad⟩ := Bool.and_eq_true_iff.mp ok
        exact .another neg (checked bad)

def check (q : Program) :=
  TemporalDefault.present (some q.args.amount) &&
    match q.args.amount.value q.sub with
    | some d => tryShift q.first q.args.rejects (signed q.sub d) &&
        second q.args q.sub d q.again
    | none => false

structure Plan (q : Program) (d : Duration) : Prop where
  present : TemporalDefault.present (some q.args.amount) = true
  amount : TemporalDefault.Material q.sub q.args.amount d
  first : Checked q.first q.args.rejects (signed q.sub d)
  rest : More q.sub d q.args q.again

theorem planned (ok : check q = true) : ∃ d, Plan q d := by
  rw [check,Bool.and_eq_true] at ok
  have c := ok.2
  cases hit : q.args.amount.value q.sub with
  | none => rw [hit] at c; cases c
  | some d =>
    rw [hit] at c
    obtain ⟨bad,again⟩ := Bool.and_eq_true_iff.mp c
    exact ⟨d,ok.1,TemporalDefault.material hit,checked bad,next again⟩

end JsProof.Test262.TemporalShiftEdge
