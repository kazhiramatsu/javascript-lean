import Test262TemporalDurationExcessCall

/-!
Trace the template interpolation before entering assert.throws. For subtraction the arrow then invokes negated(), and AddDurations performs a second negation after copying its argument.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExcess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects Objects.Temporal
open Values (Number Text)
open Objects.Temporal.DurationExcess
open TemporalInvalid (Realm Site Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys negateDuration Available)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId}
  {sub strict : Bool} {a b d : Duration} {x y : Term} {stage : Stage} {r : Realm} {e : Env}

def accepted (stage : Stage) (a : Duration) (sub : Bool) (b : Duration) :=
  signs sub b && decide (failure a sub b = some stage)

def repeatable (sub : Bool) (x : Term) : Bool :=
  (near x).any fun a =>
    accepted .addition a sub (adjust sub a) &&
    (!sub || (signs true a && BinaryDuration.smallHead a))

structure Repeatable (sub : Bool) (x : Term) (a : Duration) : Prop where
  value : Operand x a
  doubled : Cause a false a .addition
  sign : signs sub (adjust sub a) = true
  overflow : Rejected a sub (adjust sub a) .addition
  extra : sub = true → signs true a = true ∧ BinaryDuration.smallHead a = true

theorem complete (ok : repeatable sub x = true) : ∃ a, Repeatable sub x a := by
  unfold repeatable at ok
  cases h : near x with
  | none => rw [h] at ok; cases ok
  | some a =>
    rw [h,Option.any_some,Bool.and_eq_true,accepted,Bool.and_eq_true,decide_eq_true_eq] at ok
    have pair := DurationExcess.double h
    refine ⟨a,⟨pair.1,pair.2,ok.1.1,rejected ok.1.2,?_⟩⟩
    intro eq
    subst sub
    have both : signs true a && BinaryDuration.smallHead a := ok.2
    rw [Bool.and_eq_true] at both
    exact both

structure Access (strict : Bool) (r : Realm) (w : World S)
    (i fn : ObjectId) (name : String) : Prop where
  resolved : Resolved strict w.heap r.root fn (.method "Duration" true name)
  callable : r.calls fn = true
  member : ∀ call, Get call w.heap i (key name) (.object i) 2 (.normal (.object fn),w.heap)
  branded : w.slots i .duration = true

theorem access (strict : Bool) (ctx : Context e sub w)
    (stored : Stored e.base w i (.duration a)) {name fn}
    (slot : ValueSlot w.heap (e.base.prototype .duration) name fn)
    (callable : e.base.calls fn = true) : Access strict e.base w i fn name := by
  refine ⟨resolved _ (.member ctx.main.first ctx.main.second slot),callable,?_,stored.ready.branded⟩
  obtain ⟨_,base,own⟩ := slot
  exact fun _ => ⟨_,Search.parent stored.node rfl rfl (.own base own),Objects.Read.data⟩

inductive Prepare (strict : Bool) (e : Env) (w : World S) (i : ObjectId) (a : Duration) :
    Bool → ObjectId → World S → Prop where
  | same : Prepare strict e w i a false i w
  | negate {k : ObjectId} {u : World S} :
      Access strict e.base w i e.printFn "toString" →
      BinaryDuration.Displays a (BinaryDuration.format a) →
      Access strict e.base w i e.negateFn "negated" →
      Resolution.Saved (negateDuration a) (negateDuration a) →
      Make e.base w (.duration (negateDuration a)) k u →
      Prepare strict e w i a true k u

theorem prepare (strict : Bool) (ctx : Context e sub w)
    (held : Stored e.base w i (.duration a)) (ok : Repeatable sub x a) :
    ∃ k u, Prepare strict e w i a sub k u ∧
      Stored e.base u k (.duration (adjust sub a)) ∧ w.extendsHeap u := by
  cases sub with
  | false => exact ⟨_,_,.same,held,World.unchanged _⟩
  | true =>
    obtain ⟨sign,small⟩ := ok.extra rfl
    unfold signs at sign
    dsimp only at sign
    have good := Resolution.saved (of_decide_eq_true sign).1
    obtain ⟨k,u,made,stored,ext⟩ := make_duration e.base w good.output
    refine ⟨_,_,.negate (access strict ctx held ctx.printer ctx.calls.2.2) ?_
      (access strict ctx held ctx.negated ctx.calls.2.1) good made,stored,ext⟩
    exact ⟨small,DurationTime.balance_exact _ _,rfl⟩

end JsProof.Test262.TemporalDurationExcess
