import Test262TemporalInvalidInvoke

/-!
The guarded conversion and assertion are sequenced on the same world.
A callback has to finish every assertion, including both orders of
compare and all iterations of the optional offset loop.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalInvalid
open Objects Objects.Temporal Values
open GeneratorMeta (V)

variable {S : Type} {w t : World S} {r : Realm} {s : Site}
  {b : Option Fixture} {i : ObjectId} {arg : Text} {strict : Bool}

abbrev ResultOf (S : Type) := Objects.Completion V × World S
abbrev Continue (S : Type) := ISO.Goal → Text → ISO.State → World S → ResultOf S

def convert (r : Realm) (s : Site) (x : Text) (w : World S) (k : Continue S) :
    Option (ResultOf S) :=
  match s.goal with
  | none => none
  | some goal =>
    match ISO.inspectFor goal x with
    | .error _ => some (raiseRange r w)
    | .ok state => some (k goal x state w)

structure Throws (r : Realm) (s : Site) (x : Text) (w t : World S) : Prop where
  fault : Denied s x
  outcome : ∀ k, convert r s x w k = some (raiseRange r w)
  assertion : Caught r w t

theorem throws (pre : Live r s w) (goal : s.goal.isSome = true) (bad : Denied s arg) :
    ∃ t, Throws r s arg w t ∧ w.extendsHeap t := by
  obtain ⟨t,observed,pres⟩ := caught pre
  refine ⟨t,⟨bad,?_,observed⟩,pres⟩
  intro k
  cases found : s.goal with
  | none => rw [found] at goal; cases goal
  | some g =>
    obtain ⟨_,hit,_⟩ := bad _ found
    simp only [convert,found,hit]

inductive Assertions (strict : Bool) (r : Realm) (s : Site) (i : ObjectId) (x : Text) :
    World S → List Attempt → World S → Prop where
  | done {a} : Assertions strict r s i x a [] a
  | next {a mid out final test rest} :
      TemporalBuiltin.Resolved strict a.heap r.root r.fn s.target → r.calls r.fn = true →
      Invoked r s i x a test mid → Throws r s x mid out →
      Assertions strict r s i x out rest final → Assertions strict r s i x a (test::rest) final

theorem assertions (strict : Bool) {xs : List Attempt}
    (goal : s.goal.isSome = true) (live : Live r s w) (shared : Shared r w s b i)
    (bad : Denied s arg) (ok : xs.all (Attempt.admitted s b) = true) :
    ∃ t, Assertions strict r s i arg w xs t ∧ w.extendsHeap t := by
  induction xs generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨mid,call,pres⟩ := invoked arg live shared ok.1
    obtain ⟨out,observed,more⟩ := throws (live.preserved pres) goal bad
    have later := World.append pres more
    obtain ⟨t,next,kept⟩ := ih (live.preserved later) (shared.preserved later) ok.2
    exact ⟨t,.next (live.resolved strict) live.callable call observed next,World.append later kept⟩

end JsProof.Test262.TemporalInvalid
