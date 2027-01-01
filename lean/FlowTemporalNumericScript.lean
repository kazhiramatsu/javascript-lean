import FlowTemporalNumericBudget
import FlowTemporalWalkValues

/-!
Allocate the fixture and dense numeric array before reading each fresh
iteration value. The walk's body does not take any claimed final state.
Its generated world has an exact source-dependent size and leaves the
symbol supply unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNumericComposition
open Objects Objects.Temporal TemporalNumeric
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j : ObjectId} {a : Attempt} {b : Option Fixture}
  {strict : Bool} {p : TemporalNumeric.Program} {xs ys : List Attempt} {k : Like.Route}


open TemporalFutureComposition (Growth add array_growth)
open TemporalInvalidComposition (setup setup_iff)

def program (strict : Bool) (r : Realm) (e : TypeErrorInfo)
    (p : TemporalNumeric.Program) : Code S Unit :=
  (setup r p.binding).bind fun i =>
    TemporalWalk.over r (body strict r e p i) (p.numbers.map number)

theorem executed_iff :
    Trace (program strict r e p) w () t ↔ Executed strict r e p w t := by
  rw [TemporalWorld.trace_iff,program,Runs.bind_iff,Executed]
  refine exists_congr fun i => exists_congr fun u => ?_
  rw [TemporalWalk.over_iff (rel:=Body strict r e p i) (fun _ => body_iff) body_frame,
    setup_iff,List.length_map]
  constructor
  · rintro ⟨made,j,z,arr,walk⟩
    have ext := World.append (setup_growth made).extendsHeap (array_growth arr).extendsHeap
    exact ⟨j,z,made,arr,walk,World.append ext (TemporalWalk.walk_frame body_frame walk)⟩
  · rintro ⟨j,z,made,arr,walk,_⟩
    exact ⟨made,j,z,arr,walk⟩

def allocationCount (p : TemporalNumeric.Program) :=
  prepareCost p.binding + 1 + p.numbers.length * sum p.attempts

theorem growth (run : Trace (program strict r e p) w () t) :
    Growth w t (allocationCount p) 0 := by
  obtain ⟨i,u,j,z,made,arr,walk,_⟩ := executed_iff.mp run
  have all := walk_growth (fun step => body_growth step) walk
  rw [List.length_map] at all
  exact add (add (setup_growth made) (array_growth arr)) all

theorem unique (one : Executed strict r e p w u) (two : Executed strict r e p w t) :
    u = t :=
  (TemporalWorld.unique (executed_iff.mpr one) (executed_iff.mpr two)).2

end JsProof.Test262.TemporalNumericComposition
