import Test262TemporalDurationExactSumInput

/-!
Use exact time arithmetic before balancing. For this family only accept results whose recorded slots stay exact, and read the returned object through the helper with ten independently evaluated fields.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExactSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Literal)
open TemporalDurationExcess (Env Context action signs)
open TemporalInvalid (Realm Live MemberLookup Enters)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (Resolved resolved)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Resolution (Captured Saved field save)
open Objects.Temporal.SubsecondShift (maximum)
open BinaryScript.Big (run)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId} {e : Env}
  {sub strict : Bool} {a b c d : Duration} {r : Realm} {xs ys : Record} {goal : Goal}
open Objects.Temporal.DurationTime (Sum sum total)

def accepts (a : Duration) (sub : Bool) (b : Duration) (goal : Goal) :=
  signs sub b && ((sum a sub b).any fun d => decide (save d = some d) && agrees d goal)

structure Answer (e : Env) (w : World S) (a : Duration) (sub : Bool) (b d : Duration)
    (goal : Goal) : Prop where
  operation : Sum a sub b d
  stored : Saved d d
  compare : Compared e w d goal

theorem accepted (h : Context e sub w) (ok : accepts a sub b goal = true) :
    signs sub b = true ∧ ∃ d, Answer e w a sub b d goal := by
  rw [accepts,Bool.and_eq_true] at ok
  obtain ⟨sign,answer⟩ := ok
  cases step : sum a sub b with
  | none => rw [step] at answer; cases answer
  | some d =>
    rw [step,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at answer
    exact ⟨sign,d,⟨DurationTime.summed step,Resolution.saved answer.1,compared h answer.2⟩⟩

theorem Answer.exact (h : Answer e w a sub b d goal) :
    d.normalized = total a sub b ∧ d.fields = expectation goal := by
  have eq := TemporalHelpers.duration_result h.compare.helper
  have inj {xs ys : List Int} (same : xs.map Literal.integer = ys.map Literal.integer) :
      xs = ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> cases same; rfl
    | cons x xs ih =>
      cases ys with
      | nil => cases same
      | cons y ys =>
        obtain ⟨value,rest⟩ := List.cons.inj same
        cases value
        exact congrArg (List.cons x) (ih rest)
  exact ⟨h.operation.exact,(inj eq).symm⟩

structure Call (strict : Bool) (e : Env) (w : World S) (i j : ObjectId)
    (a : Duration) (sub : Bool) (b : Duration) (goal : Goal) (t : World S) : Prop where
  resolves : Resolved strict w.heap e.base.root e.base.fn (action sub).target
  callable : e.base.calls e.base.fn = true
  left : Stored e.base w i (.duration a)
  lookup : MemberLookup e.base (action sub) w i
  enters : Enters (action sub) w i [.object j]
  returned : ∃ u k d, TemporalDurationExcess.Convert e.base w j b sub u ∧
    Make e.base u (.duration d) k t ∧ Stored e.base t k (.duration d) ∧
    k ≠ i ∧ k ≠ j ∧ Answer e t a sub b d goal
  unchanged : Stored e.base t i (.duration a) ∧ Stored e.base t j (.duration b)

theorem fresh (old : Stored r w i (.duration a)) (new : Make r w (.duration d) k t) :
    k ≠ i := by
  intro eq
  have missing := new.created.2.1
  rw [eq,old.node] at missing
  cases missing

theorem call (strict : Bool) (h : Context e sub w)
    (left : Stored e.base w i (.duration a)) (right : Stored e.base w j (.duration b))
    (ok : accepts a sub b goal = true) :
    ∃ t, Call strict e w i j a sub b goal t ∧ w.extendsHeap t := by
  obtain ⟨sign,d,answer⟩ := accepted h ok
  obtain ⟨u,converted,wu⟩ := TemporalDurationExcess.convert right sign
  obtain ⟨k,t,made,stored,ut⟩ := make_duration e.base u answer.stored.output
  have ext := World.append wu ut
  obtain ⟨_,d',observed⟩ := accepted (h.keep ext) ok
  have eq := observed.operation.unique answer.operation
  subst d'
  have ready : TemporalInvalid.Ready e.base w (action sub).family i := left.ready
  exact ⟨_,⟨h.main.resolved strict,h.main.callable,left,
    ready.method h.main (by cases sub <;> rfl),TemporalInvalid.enters ready _,
    ⟨_,_,_,converted,made,stored,fresh (left.keep wu) made,fresh (right.keep wu) made,observed⟩,
    left.keep ext,right.keep ext⟩,ext⟩

end JsProof.Test262.TemporalDurationExactSum
