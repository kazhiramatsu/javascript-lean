import Test262TemporalStringPrecisionCall

/-!
Bind the one fresh receiver, then evaluate every statement with
the heap returned by the previous call. The final state still contains
the original payload. The clean prototype assumptions have a witness.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringPrecision
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Options (Field Step)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.StringPrecision (Setting annotation printValue Printed)
open TemporalInvalid (Realm Site Ready Live)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalLex (Reader take word string endTest)

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {b : Bag}
  {i j fn : ObjectId} {cfg : Setting} {v : Payload}
variable {p : Program}

inductive Runs (strict : Bool) (r : Realm) (fn : ObjectId) (v : Payload) (i : ObjectId) :
    World S → List Query → World S → Prop where
  | nil {w : World S} : Runs strict r fn v i w [] w
  | step {w u t : World S} {q qs} {j : ObjectId} :
      Observed strict r fn v i w q j u → Runs strict r fn v i u qs t →
      Runs strict r fn v i w (q::qs) t

theorem runs (strict : Bool) (live : Live r (site v.family) w) (clean : Pristine r fn w)
    (saved : Saved r w v i) {qs : List Query} (ok : qs.all (Query.test v) = true) :
    ∃ t, Runs strict r fn v i w qs t ∧ Saved r t v i ∧ w.extendsHeap t := by
  induction qs generalizing w with
  | nil => exact ⟨_,.nil,saved,World.unchanged _⟩
  | cons q qs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨j,u,result,ext⟩ := call strict live clean saved one
    obtain ⟨t,rest,item,more⟩ := ih (live.preserved ext) (clean.more ext) result.receiver tail
    exact ⟨_,.step result rest,item,World.append ext more⟩

structure Executed (strict : Bool) (r : Realm) (fn : ObjectId) (w : World S) (p : Program)
    (v : Payload) (i : ObjectId) (u t : World S) : Prop where
  source : p.input.Valid v
  path : TemporalBuiltin.Resolved strict w.heap r.root r.ctor (.ctor p.input.family.name)
  created : w.create r.prototype v = some (i,u)
  fresh : w.Created r.prototype v i u
  lexical : TemporalBuiltin.Bound strict p.receiver i
  sequence : Runs strict r fn v i u p.steps t
  kept : Saved r t v i
  ext : w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r fn} {w : World S}, Live r (site p.input.family) w → Pristine r fn w →
    ∃ v i u t, Executed strict r fn w p v i u t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  intro S r fn w live clean
  unfold check at ok
  cases h : p.input.evaluate with
  | none => rw [h] at ok; cases ok
  | some v =>
    rw [h] at ok
    have args := TemporalConstruct.valid h
    obtain ⟨i,u,created,fresh⟩ := World.created w r.prototype args.2.2.2
    have ext := fresh.2.2.2.2.2.2
    have ready : Saved r u v i :=
      ⟨⟨v,fresh.2.2.2.1,rfl,fresh.1,fresh.2.2.1⟩,fresh.2.2.2.1⟩
    have later := live.preserved ext
    rw [← args.2.2.1] at later
    obtain ⟨t,steps,kept,more⟩ := runs strict later (clean.more ext) ready (qs := p.steps) ok
    exact ⟨v,i,u,t,args,TemporalBuiltin.resolved strict (.ctor live.first),created,fresh,
      TemporalBuiltin.bound _ _ _,steps,kept,World.append ext more⟩

theorem realized {strict : Bool} (pass : Verified strict p) :
    ∃ r fn, ∃ w : World Unit, Live r (site p.input.family) w ∧ Pristine r fn w ∧
      ∃ v i u t, Executed strict r fn w p v i u t := by
  obtain ⟨r,fn,w,live,clean⟩ := TemporalPrecision.witness (site p.input.family)
  exact ⟨r,fn,w,live,clean,pass live clean⟩

end JsProof.Test262.TemporalStringPrecision
