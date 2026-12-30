import Test262TemporalDisplayRoundWalk

/-!
After a caught exception, continue in the resulting heap. Both ends of
the PlainDateTime range use freshly constructed, distinct receivers.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live Ready Caught)
open TemporalLex (take Reader word string arrow)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalStringPrecision (Query Saved Observed Bound bound site)
open Objects.Temporal.Options (Field Measure Step)
open Objects.Temporal.DisplayRound
open TemporalDisplayPlural (Built build str)
open TemporalDisplayUnits (Context)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open GeneratorMeta (key V ascii)
open Rounding (Mode)
variable {v : Payload} {s x y : Text} {xs : List Text} {f : Family}
variable {S : Type} {r : Realm} {fn i j k m a : ObjectId} {w t z h : World S}
variable {strict : Bool} {b : Bag} {n : Nat} {mode : Mode}
variable {p : Program} {q : Phase}

structure Done (strict : Bool) (r : Realm) (fn : ObjectId) (q : Phase) (v : Payload)
    (i : ObjectId) (w z : World S) : Prop where
  fresh : w.heap.node i = none
  ran : ∃ h, Built strict r q.input v i w h ∧
    Bound strict q.name (.object i) ∧ Executed strict r fn v i h z q.body
  result : Context r fn v i z
  extendsWorld : w.extendsHeap z

theorem phase (strict : Bool) (live : Live r (site q.input.family) w)
    (clean : Pristine r fn w) (ok : q.good = true) :
    ∃ v i z, Done strict r fn q v i w z := by
  unfold Phase.good at ok
  cases e : q.input.evaluate with
  | none => rw [e] at ok; cases ok
  | some x =>
    rw [e] at ok
    obtain ⟨i,h,made⟩ := build strict live e
    have current := live.preserved made.ext
    rw [← made.values.2.2.1] at current
    have ctx := Context.mk current (clean.more made.ext) made.saved
    obtain ⟨z,run,hz⟩ := execute (body := q.body) strict ctx ok
    exact ⟨_,i,z,made.stored.2.1,⟨h,made,bound _ _ _,run⟩,
      ctx.keep hz,World.append made.ext hz⟩

def Run (strict : Bool) (r : Realm) (fn : ObjectId) (p : Program) (w z : World S) :=
  ∃ v i h, Done strict r fn p.first v i w h ∧ Saved r z v i ∧ w.extendsHeap z ∧
    match p.second with
    | none => h = z
    | some other => p.first.name ≠ other.name ∧
      ∃ u j, i ≠ j ∧ Done strict r fn other u j h z

def Verified (strict : Bool) (p : Program) :=
  (site p.first.input.family).target.Listed ∧
    ∀ (S : Type) r fn (w : World S), Live r (site p.first.input.family) w → Pristine r fn w →
      ∃ z, Run strict r fn p w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  unfold check at ok
  dsimp only at ok
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨_,listed⟩,one⟩,second⟩ := ok
  refine ⟨TemporalBuiltin.listed listed,?_⟩
  intro S r fn w live clean
  obtain ⟨v,i,h,first⟩ := phase strict live clean one
  unfold Run
  cases next : p.second with
  | none => exact ⟨h,v,i,h,first,first.result.saved,first.extendsWorld,rfl⟩
  | some other =>
    rw [next] at second
    obtain ⟨checkNames,ok⟩ := Bool.and_eq_true_iff.mp second
    obtain ⟨diff,same⟩ := of_decide_eq_true checkNames
    have start := live.preserved first.extendsWorld
    rw [same] at start
    obtain ⟨u,j,z,last⟩ := phase (q := other) strict start first.result.clean ok
    have distinct : i ≠ j := by
      intro eq
      obtain ⟨_,_,_,_,present⟩ := first.result.saved.ready
      have absent := last.fresh
      rw [← eq,present] at absent
      cases absent
    exact ⟨z,v,i,h,first,first.result.saved.keep last.extendsWorld,
      World.append first.extendsWorld last.extendsWorld,diff,u,j,distinct,last⟩

theorem realized (ok : Verified strict p) :
    ∃ r fn, ∃ w : World Unit, Live r (site p.first.input.family) w ∧ Pristine r fn w ∧
      ∃ z, Run strict r fn p w z := by
  obtain ⟨r,fn,w,live,clean⟩ := TemporalPrecision.witness (site p.first.input.family)
  exact ⟨r,fn,w,live,clean,ok.2 _ _ _ _ live clean⟩

end JsProof.Test262.TemporalDisplayRound
