import FlowTemporalPrecisionSeries

/-!
A declaration allocates exactly its instance. A comparison has three
allocations in both settings branches. Expose the final local bindings
as a stable result and the existing heap as a frame for a continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPrecisionComposition
open Objects Objects.Temporal TemporalPrecision
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live)
open TemporalRound (Point Held Created)
open TemporalDelta (Pair site operand)
open TemporalConstruct (Literal)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open Values (Text)
open Precision (Fields Settings)
variable {S : Type} {w t u v z : World S} {r : TemporalInvalid.Realm}
  {strict helper since : Bool} {p : TemporalPrecision.Program}
  {sys : Machine S} {i j k fn : ObjectId} {a b : Point}
  {q : Query} {s : Settings} {bag : Bag} {d : Duration} {f : Family}
  {ctx : Context} {loc dest : Env ObjectId}

open TemporalDeltaComposition (spawned after_create)
variable {item : Instruction} {xs : List Instruction} {endLoc : Env ObjectId}

def allocations : Instruction → Nat
  | .declare .. => 1
  | .compare .. => 3

def count : List Instruction → Nat
  | [] => 0
  | x::xs => allocations x + count xs

theorem action_frame (step : effect strict ctx r fn loc dest w t item) :
    w.extendsHeap t ∧ t.heap.nodes.length = w.heap.nodes.length + allocations item ∧
      t.symbol = w.symbol := by
  cases item with
  | declare =>
    obtain ⟨_,_,_,_,made,_⟩ := step
    exact ⟨(after_create made).1,(spawned made).2⟩
  | compare =>
    obtain ⟨⟨_,_,_,_,_,_,_,_,called⟩,_⟩ := step
    obtain ⟨heap,len,sym,_⟩ := call_frame called
    exact ⟨heap,len,sym⟩

theorem post (run : Segment strict ctx r fn loc xs w dest t) :
    w.extendsHeap t ∧ t.heap.nodes.length = w.heap.nodes.length + count xs ∧
      t.symbol = w.symbol := by
  induction xs generalizing loc w with
  | nil =>
    cases TemporalWorld.trace_iff.mp run
    exact ⟨World.unchanged _,rfl,rfl⟩
  | cons item xs ih =>
    rw [Segment,compile,TemporalWorld.bind_iff] at run
    obtain ⟨_,_,step,tail⟩ := run
    obtain ⟨wt,len,sym⟩ := action_frame (instruction_iff.mp (TemporalWorld.trace_iff.mp step))
    obtain ⟨tz,size,keep⟩ := ih tail
    refine ⟨World.append wt tz,?_,keep.trans sym⟩
    rw [size,len,count,Nat.add_assoc]

theorem unique (one : Segment strict ctx r fn loc xs w dest t)
    (two : Segment strict ctx r fn loc xs w endLoc u) : dest = endLoc ∧ t = u :=
  TemporalWorld.unique one two

theorem appended {A : Type} {next : Env ObjectId → Code S A} {out : A}
    (left : Segment strict ctx r fn loc xs w dest t) :
    TemporalWorld.Trace ((compile strict ctx r fn loc xs).bind next) w out z ↔
      TemporalWorld.Trace (next dest) t out z := by
  rw [TemporalWorld.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    obtain ⟨rfl,rfl⟩ := unique left first
    exact rest
  · exact fun more => ⟨_,_,left,more⟩

theorem runs_size (exec : Runs strict ctx r fn loc xs w z) :
    w.extendsHeap z ∧ z.heap.nodes.length = w.heap.nodes.length + count xs ∧
      z.symbol = w.symbol := by
  obtain ⟨_,run⟩ := execution_iff.mpr exec
  exact post run

theorem runs_unique (one : Runs strict ctx r fn loc xs w t)
    (two : Runs strict ctx r fn loc xs w u) : t = u := by
  obtain ⟨_,first⟩ := execution_iff.mpr one
  obtain ⟨_,second⟩ := execution_iff.mpr two
  exact (unique first second).2

end JsProof.Test262.TemporalPrecisionComposition
