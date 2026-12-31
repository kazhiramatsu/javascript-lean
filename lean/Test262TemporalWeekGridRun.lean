import Test262TemporalWeekGridCounter

/-!
Construct a complete trace by induction on the remaining iterations. The false guard at the successor of the upper bound ends the loop. Sequential blocks preserve the same heap and getter.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Source Realm Live Lookup Converted Obtained)
open Projection (Scalar)
open TemporalLex (Reader take word string endTest)
open GeneratorMeta (key V ascii)
variable {S : Type} {w u t z : World S} {i j : ObjectId} {s : Site} {r : Realm}
  {a : Row} {b : Block} {l : Loop} {p : Program} {x : Receiver} {v y : Payload}
  {strict : Bool} {k : Nat}
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TemporalStringPrecision (Bound bound)
variable {e : Extra} {src : Source}
open TemporalBuiltin (Resolved resolved)
open CountedLoop (value Increment exact_increment)
open TopLevel (Env)

inductive Iterations (strict : Bool) (r : Realm) (e : Extra) (s : Site) (l : Loop) :
    Nat → World S → World S → Prop where
  | stop {w : World S} : leq (l.last+1) l.last = false → fresh strict (l.last+1) →
      Iterations strict r e s l (l.last+1) w w
  | more {k : Nat} {w t z : World S} {i : ObjectId} :
      Counter strict l k → Step strict r e s (l.atIndex k) w t i →
      Iterations strict r e s l (k+1) t z → Iterations strict r e s l k w z

theorem iterations (strict : Bool) (home : Home r e s w) (ok : CheckedLoop s l)
    {n : Nat} (lo : l.initial ≤ k) (endAt : k+n = l.last+1) :
    ∃ z, Iterations strict r e s l k w z ∧ w.extendsHeap z := by
  induction n generalizing k w with
  | zero =>
    rw [Nat.add_zero] at endAt
    rw [endAt]
    exact ⟨_,.stop (exits ok) (enterCounter _ _),World.unchanged _⟩
  | succ n ih =>
    rw [Nat.add_succ] at endAt
    have high := Nat.le_trans (Nat.le_add_right k n) (Nat.le_of_eq (Nat.succ.inj endAt))
    obtain ⟨_,t,one⟩ := step strict home (ok.all k lo high)
    rw [← Nat.succ_add] at endAt
    obtain ⟨z,rest,tz⟩ := ih (home.keep one.ext) (Nat.le_trans lo (Nat.le_succ k)) endAt
    exact ⟨_,.more (counter strict ok high) one rest,World.append one.ext tz⟩

def Executes (strict : Bool) (r : Realm) (e : Extra) (s : Site) (w t : World S) : Block → Prop
  | .once a => ∃ i, Step strict r e s a w t i
  | .count l => Iterations strict r e s l l.initial w t

theorem execute (strict : Bool) (home : Home r e s w) (ok : Accepted s b) :
    ∃ t, Executes strict r e s w t b ∧ w.extendsHeap t := by
  cases ok with
  | once good =>
    obtain ⟨_,_,one⟩ := step strict home good
    exact ⟨_,⟨_,one⟩,one.ext⟩
  | count ok =>
    exact iterations strict home ok (Nat.le_refl _)
      (Nat.add_sub_of_le (Nat.le_trans ok.start (Nat.le_succ _)))

inductive Runs (strict : Bool) (r : Realm) (e : Extra) (s : Site) :
    List Block → World S → World S → Prop where
  | done {w : World S} : Runs strict r e s [] w w
  | next {b : Block} {bs : List Block} {w t z : World S} :
      Executes strict r e s w t b → Runs strict r e s bs t z → Runs strict r e s (b::bs) w z

theorem runs (strict : Bool) (home : Home r e s w) {bs : List Block}
    (ok : ∀ b, b ∈ bs → Accepted s b) : ∃ z, Runs strict r e s bs w z ∧ w.extendsHeap z := by
  induction bs generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons b bs ih =>
    obtain ⟨t,run,wt⟩ := execute strict home (ok _ (.head _))
    obtain ⟨z,more,tz⟩ := ih (home.keep wt) (fun y h => ok y (.tail b h))
    exact ⟨_,.next run more,World.append wt tz⟩

end JsProof.Test262.TemporalWeekGrid
