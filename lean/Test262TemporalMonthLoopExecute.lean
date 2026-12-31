import Test262TemporalMonthLoopVisit

/-!
Declare both global variables once. Each year reinitializes the month counter, executes all twelve body scopes and retains the expanded heap across the next year.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthLoop
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Host Start)
open TemporalDay (Extension)
open TemporalMove (Context State make)
open TemporalLex (take)
open GeneratorMeta (V key)
open TopLevel (Env)
open CountedLoop (checks Increment value)
open TemporalChain (Global Write)
variable {S : Type} {r : Host} {p : Program} {fn i : ObjectId} {v : DateValue}
  {w t z : World S} {a b d : Calendars} {e f g : Env} {strict : Bool} {y m : Nat}
variable {s u : Frame S} {k : Key} {body : Action S} {keep : Frame S → Prop}
  {test : Nat → Bool} {stop count : Nat}

def Allowed (target : Object) :=
  target.extensible = true ∧ ∀ k ∈ names, target.own k = none

def Runs (strict : Bool) (r : Host) (fn : ObjectId) (p : Program)
    (w : World S) (a : Calendars) (target : Object) :=
  ∃ e z, TemporalChain.Declare strict ⟨target,[]⟩ names e ∧
    Loop strict year p.start p.stop (Year strict r fn p) ⟨e,w,a⟩ z ∧
    Counter strict z year p.stop ∧ Ready r fn p z ∧
    Extension w a z.world z.calendar

theorem runs (strict : Bool) (ok : check p = true) (live : Live r fn p w)
    (a : Calendars) {target : Object} (can : Allowed target) : Runs strict r fn p w a target := by
  rw [check,Bool.and_eq_true] at ok
  obtain ⟨lt,limit,_⟩ := of_decide_eq_true ok.1
  obtain ⟨e,decl,vars,locals,_⟩ := TemporalChain.declare (ks := names) (e := ⟨target,[]⟩)
    strict (by decide) can.1 (fun k h => ⟨rfl,can.2 k h⟩)
  have start : Ready r fn p ⟨e,w,a⟩ := ⟨live,vars,locals⟩
  obtain ⟨z,steps,endAt,_,count,ext⟩ := loop (yearBody strict r fn p) (by decide)
    (fun _ _ => trivial) (Nat.le_of_lt lt)
    (Nat.le_trans limit (by decide : 10000 ≤ 2^53)) ok.2 start trivial
  exact ⟨e,z,decl,steps,count,endAt,ext⟩

open TemporalLunarDelta.Sample (realm world)

structure Verified (strict : Bool) (p : Program) : Prop where
  method : p.params.factory.Listed
  getter : "monthCode" ∈ TemporalAPI.getters p.kind.family.name
  execute : ∀ {S : Type} {r fn} {w : World S} (a : Calendars) (target : Object),
    Live r fn p w → Allowed target → Runs strict r fn p w a target
  concrete : Runs strict realm.prior 25 p (world p.params) (fun _ => none) {}

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  refine ⟨TemporalBuiltin.listed (TemporalMerge.known p.kind).1,?_,
    fun a _ h good => runs strict ok h a good,runs strict ok (possible p) _ ⟨rfl,fun _ _ => rfl⟩⟩
  apply TemporalGetter.member
  cases p.kind <;> rfl

end JsProof.Test262.TemporalMonthLoop
