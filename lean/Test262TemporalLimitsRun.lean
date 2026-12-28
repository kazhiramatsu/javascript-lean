import Test262TemporalLimitsEffects

/-!
Resolve and invoke every call on the current heap. Each ordered group
can be run again on a later heap, including from a nested offset loop.
The action list records source order even for two comparisons.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalLimits
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Fixture Ready Live)

open Values (Text)
open TemporalInvalid (Attempt)
open ISO.Bounds (Stamp Policy Verdict Answer Reason)

variable {s : Site} {b : Option Fixture} {a : Attempt} {v : Stamp} {o : Verdict}
  {x : Text} {success : Bool} {p : Program}
open TemporalText (Bound)
open TemporalInvalid (Caught BeforeString)
variable {S : Type} {r : Realm} {w t : World S} {i : ObjectId} {strict : Bool}
open TemporalOffset (Available Walk Step)
open TemporalInvalid (Invoked)
variable {calls : List Attempt} {xs : List Text} {j : ObjectId}

inductive Calls (strict : Bool) (r : Realm) (s : Site) (b : Option Fixture)
    (i : ObjectId) (x : Text) (success : Bool) :
    World S → List Attempt → World S → Prop where
  | done {w : World S} : Calls strict r s b i x success w [] w
  | more {w u z t : World S} {a : Attempt} {as : List Attempt} {v : Stamp} {o : Verdict} :
      TemporalBuiltin.Resolved strict w.heap r.root r.fn s.target → r.calls r.fn = true →
      Bound r w s b i → Invoked r s i x w a u →
      CheckedCall s b x success a v o → Delivered r u s b i a v o z →
      Calls strict r s b i x success z as t →
      Calls strict r s b i x success w (a::as) t

/-- Object literal shorthand captures the current iteration binding.
    A subsequent ordinary Get returns exactly that mode, with no
    opportunity for an inherited option to change the conversion. -/
theorem option_read {u : World S} {mode : Text}
    (hit : Invoked r s i x w (.offset mode) u) :
    w.heap.node w.heap.nodes.length = none ∧
    IntrinsicOwn.Reads u.heap w.heap.nodes.length (GeneratorMeta.key "offset")
      (.primitive (.text mode)) := by
  cases hit
  obtain ⟨fresh,node,_⟩ := World.push_state w (TemporalInvalid.options r mode) none
  exact ⟨fresh,IntrinsicOwn.reads (w := true) (e := true) (c := true) node (Object.own_put _ _ _)⟩

theorem run (strict : Bool) (pre : Live r s w) (stored : Bound r w s b i)
    (ok : calls.all (expect s b x success) = true) :
    ∃ t, Calls strict r s b i x success w calls t ∧ w.extendsHeap t := by
  induction calls generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons a as ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨v,o,h⟩ := inspect ok.1
    obtain ⟨u,entry,wu⟩ := TemporalInvalid.invoked x pre stored.ready h.admitted
    obtain ⟨z,step,uz⟩ := delivered (pre.preserved wu) (stored.preserved wu) h
    have wz := World.append wu uz
    obtain ⟨t,rest,zt⟩ := ih (pre.preserved wz) (stored.preserved wz) ok.2
    exact ⟨_,.more (pre.resolved strict) pre.callable stored entry h step rest,World.append wz zt⟩

def Body (strict : Bool) (r : Realm) (s : Site) (b : Option Fixture)
    (i : ObjectId) (success : Bool) (calls : List Attempt) : Step S :=
  fun x w t => Calls strict r s b i x success w calls t

theorem loop (strict : Bool) (pre : Live r s w) (stored : Bound r w s b i)
    (items : Available w j xs.length 0 xs) (ok : Group s b xs success calls) :
    ∃ t, Walk (Body strict r s b i success calls) j xs.length w 0 xs t ∧ w.extendsHeap t := by
  refine TemporalOffset.walk _ _ items ?_ ok.valid
  intro x u pres h
  exact run strict (pre.preserved pres) (stored.preserved pres) h

theorem again (items : Available w j xs.length 0 xs) (later : w.extendsHeap t) :
    Available t j xs.length 0 xs :=
  ⟨items.1,fun _ e => items.2 _ (World.append later e)⟩

end JsProof.Test262.TemporalLimits
