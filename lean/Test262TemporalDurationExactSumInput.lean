import Test262TemporalDurationExactSumExpected

/-!
Allocate two argument bags and two distinct Duration instances in evaluation order. Preserve the field reads and the first object's slots through the second factory call.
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

structure From (strict : Bool) (e : Env) (w : World S) (xs : Record)
    (i : ObjectId) (t : World S) : Prop where
  resolves : Resolved strict w.heap e.base.root e.fromFn (.method "Duration" false "from")
  callable : e.base.calls e.fromFn = true
  input : Usable e w xs
  reads : ∃ j u, TemporalTypes.Made e.base w (fields xs) j u ∧
    u.internal j = none ∧ TemporalTypes.Access u j (fields xs) durationKeys .proceed ∧
    Make e.base u (.duration (actual xs)) i t
  output : Stored e.base t i (.duration (actual xs))

theorem create (strict : Bool) (ctx : Context e sub w) (ok : usable xs = true) :
    ∃ i t, From strict e w xs i t ∧ w.extendsHeap t := by
  have input := usableFields ctx ok
  have good := input.bag
  rw [TemporalTypes.validDuration,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at good
  obtain ⟨j,u,bag,stored,wu⟩ := TemporalTypes.made e.base w (fields xs)
  have reads := TemporalTypes.access stored (ctx.keep wu).clean (of_decide_eq_true good.1.1.2)
  obtain ⟨i,t,made,slot,ut⟩ := make_duration e.base u input.valid.output
  exact ⟨_,_,⟨resolved _ (.method ctx.main.first ctx.factory),ctx.calls.1,input,
    ⟨_,_,bag,stored.2,reads,made⟩,slot⟩,World.append wu ut⟩

structure Prepared (strict : Bool) (e : Env) (w : World S) (xs ys : Record)
    (i j : ObjectId) (t : World S) : Prop where
  separate : i ≠ j
  inputs : ∃ u, From strict e w xs i u ∧ From strict e u ys j t
  left : Stored e.base t i (.duration (actual xs))
  right : Stored e.base t j (.duration (actual ys))

theorem prepare (strict : Bool) (ctx : Context e sub w)
    (lhs : usable xs = true) (rhs : usable ys = true) :
    ∃ i j t, Prepared strict e w xs ys i j t ∧ w.extendsHeap t := by
  obtain ⟨i,u,first,wu⟩ := create strict ctx lhs
  obtain ⟨j,t,second,ut⟩ := create strict (ctx.keep wu) rhs
  have ne : i ≠ j := by
    intro eq
    obtain ⟨k,v,made,_,_,step⟩ := second.reads
    have absent := step.created.2.1
    have ext : u.extendsHeap v := by
      rw [made.2.2]
      exact (World.push_state _ _ _).2.2.2
    have kept := (first.output.keep ext).node
    rw [eq,absent] at kept
    cases kept
  exact ⟨_,_,_,⟨ne,⟨_,first,second⟩,first.output.keep ut,second.output⟩,World.append wu ut⟩

end JsProof.Test262.TemporalDurationExactSum
