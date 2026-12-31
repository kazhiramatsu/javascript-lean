import Test262TemporalDurationExcessLoop

/-!
The single variable is passed as its own argument, whereas two factory calls create distinct objects. In either case the receiver and argument survive the exception.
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

def enough (stage : Stage) (sub : Bool) (x y : Term) :=
  x.convert.any fun a => y.convert.any fun b => accepted stage a sub b

structure Pair (strict : Bool) (e : Env) (w : World S) (stage : Stage)
    (x : Term) (sub : Bool) (y : Term) (t : World S) : Prop where
  step : ∃ a i u b j v, Factory strict e w x a i u ∧ Factory strict e u y b j v ∧
    i ≠ j ∧ Invoke strict e.base v i j a b sub stage t

theorem pair (strict : Bool) (h : Context e sub w) (ok : enough stage sub x y = true) :
    ∃ t, Pair strict e w stage x sub y t ∧ w.extendsHeap t := by
  unfold enough at ok
  cases left : x.convert with
  | none => rw [left] at ok; cases ok
  | some a =>
    rw [left,Option.any_some] at ok
    cases right : y.convert with
    | none => rw [right] at ok; cases ok
    | some b =>
      rw [right,Option.any_some,accepted,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨i,u,first,wu⟩ := factory strict h (operand left)
      obtain ⟨j,v,last,uv⟩ := factory strict (h.keep wu) (operand right)
      have ext := World.append wu uv
      obtain ⟨t,step,vt⟩ := invoke strict (h.keep ext) (first.output.keep uv) last.output ok.1 (rejected ok.2)
      have ne : i ≠ j := by
        intro eq
        obtain ⟨n,k,s,made,_,out⟩ := last.conversion
        have missing := out.created.2.1
        have node := first.output.node
        have ext' : u.extendsHeap s := by
          rw [made.2.2]
          exact (World.push_state _ _ _).2.2.2
        have kept := (ext'.2 _ _ node).1
        rw [eq,missing] at kept
        cases kept
      exact ⟨_,⟨_,_,_,_,_,_,first,last,ne,step⟩,World.append ext vt⟩

def Single (strict : Bool) (e : Env) (w : World S) (x : Term) (t : World S) :=
  ∃ a i u, Factory strict e w x a i u ∧
    Invoke strict e.base u i i a a false .addition t

theorem single (strict : Bool) (h : Context e false w) (ok : repeatable false x = true) :
    ∃ t, Single strict e w x t ∧ w.extendsHeap t := by
  obtain ⟨a,info⟩ := complete ok
  obtain ⟨i,u,made,wu⟩ := factory strict h info.value
  obtain ⟨t,step,ut⟩ := invoke strict (h.keep wu) made.output made.output info.sign info.overflow
  exact ⟨_,⟨_,_,_,made,step⟩,World.append wu ut⟩

end JsProof.Test262.TemporalDurationExcess
