import Test262TemporalDurationExactSumAdd

/-!
The two factories run before the optional BigInt initializer. The final helper reads fields of the actual fresh return object in the same heap.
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

structure Program where
  left : Record
  right : Record
  subtract : Bool
  goal : Goal
  deriving Lean.ToExpr

def check (p : Program) :=
  usable p.left && usable p.right && accepts (actual p.left) p.subtract (actual p.right) p.goal

structure Executed (strict : Bool) (e : Env) (w : World S) (p : Program) (t : World S) : Prop where
  known : (action p.subtract).target.Listed
  trace : ∃ i j v, Prepared strict e w p.left p.right i j v ∧
    (∀ src flag, p.goal = .fromTime src flag → TimeComputed e v src (nanos src)) ∧
    Call strict e v i j (actual p.left) p.subtract (actual p.right) p.goal t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {e : Env} {w : World S}, Context e p.subtract w →
    ∃ t, Executed strict e w p t ∧ w.extendsHeap t

theorem verified {p} (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S e w h
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨i,j,v,args,wv⟩ := prepare strict h ok.1.1 ok.1.2
  obtain ⟨t,used,vt⟩ := call strict (h.keep wv) args.left args.right ok.2
  refine ⟨_,⟨?_,_,_,_,args,fun src _ _ => computes (h.keep wv) src,used⟩,World.append wv vt⟩
  apply TemporalBuiltin.listed
  cases p.subtract <;> decide

theorem realized {p} (ok : check p = true) (strict : Bool) :
    ∃ e, ∃ w t : World Unit, Context e p.subtract w ∧ Executed strict e w p t := by
  have ctx := TemporalDurationExcess.Example.context p.subtract
  obtain ⟨t,done,_⟩ := verified ok strict ctx
  exact ⟨_,_,_,ctx,done⟩

end JsProof.Test262.TemporalDurationExactSum
