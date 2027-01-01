import FlowTemporalTextEntry
import FlowTemporalPath

/-!
An object argument converts to a fresh copy for each operand position.
When the source tests both orders the second method lookup observes the
heap left by the first comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalTextComposition
open Objects Objects.Temporal TemporalText
open GeneratorMeta (V num)
open TemporalInvalid (Site Live Ready)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff slot)
open IntrinsicOwn (Reads)
open Flow (Runs)
variable {S : Type} {w t u z : World S} {r : TemporalInvalid.Realm} {strict helpers : Bool}
  {p : TemporalText.Program} {sys : Machine S} {i a : ObjectId} {f : Family}
  {e : TemporalText.Example} {v : ISO.Reading} {b : Option ISO.Reading} {out : Answers}

open TemporalWorld (path path_step)
open TemporalInvalidComposition (test_step)

def freshValue (r : TemporalInvalid.Realm) (v : ISO.Reading) : Code S Unit :=
  (TemporalFields.create r.prototype v.payload).bind fun _ => .done ()

theorem fresh_iff : Runs sys (freshValue r v) w () t ↔ Fresh r w v t := by
  rw [freshValue,Runs.bind_iff]
  constructor
  · rintro ⟨i,_,made,done⟩
    cases done
    exact ⟨i,TemporalFields.create_iff.mp made⟩
  · rintro ⟨i,ok⟩
    exact ⟨i,_,TemporalFields.create_iff.mpr ok,.done⟩

theorem fresh_preserves (made : Fresh r w v t) : w.extendsHeap t := by
  obtain ⟨_,_,stored⟩ := made
  exact stored.2.2.2.2.2.2

def compareValues (r : TemporalInvalid.Realm) (x y : ISO.Reading) : Code S Unit :=
  seq (freshValue r x) (seq (freshValue r y) (ensure (decide (x.payload = y.payload))))

variable {other : ISO.Reading}

theorem compare_iff : Runs sys (compareValues r v other) w () t ↔
    ∃ u, Fresh r w v u ∧ Fresh r u other t ∧ ISO.compareEqual v other = some (.comparison 0) := by
  rw [compareValues,seq_iff]
  constructor
  · rintro ⟨u,first,tail⟩
    obtain ⟨_,second,next⟩ := seq_iff.mp tail
    obtain ⟨eq,rfl⟩ := ensure_iff.mp next
    exact ⟨u,fresh_iff.mp first,fresh_iff.mp second,ISO.comparison_iff.mpr ⟨of_decide_eq_true eq,rfl⟩⟩
  · rintro ⟨u,first,second,eq⟩
    exact ⟨u,fresh_iff.mpr first,seq_iff.mpr ⟨_,fresh_iff.mpr second,
      ensure_iff.mpr ⟨decide_eq_true (ISO.comparison_iff.mp eq).1,rfl⟩⟩⟩

def compareTwice (strict : Bool) (r : TemporalInvalid.Realm) (f : Family)
    (v other : ISO.Reading) : Code S Unit :=
  seq (compareValues r v other)
    (seq (path strict {} r.root r.fn (Site.mk f .compare).target) (compareValues r other v))

theorem compare_twice_iff : Runs sys (compareTwice strict r f v other) w () t ↔
    Converted strict r w v (.both f) (some other) t := by
  rw [compareTwice,seq_iff]
  constructor
  · rintro ⟨_,left,right⟩
    obtain ⟨_,one,two,x⟩ := compare_iff.mp left
    obtain ⟨read,more⟩ := path_step.mp right
    obtain ⟨_,three,four,y⟩ := compare_iff.mp more
    exact .both one two x read three four y
  · intro proof
    cases proof with
    | both one two x read three four y =>
      exact ⟨_,compare_iff.mpr ⟨_,one,two,x⟩,path_step.mpr ⟨read,compare_iff.mpr ⟨_,three,four,y⟩⟩⟩

end JsProof.Test262.TemporalTextComposition
