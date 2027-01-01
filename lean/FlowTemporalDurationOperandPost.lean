import FlowTemporalDurationOperandRun

/-!
A copy allocates an operand followed by its duplicate. A shift also allocates
a receiver before the operand and an intermediate duration before its answer.
The VM determines both reference positions and preserves the ambient graph.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationOperandComposition
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (key V)
open TemporalInvalid (Realm Site)
open TemporalConstruct (Input Literal)
open TemporalHelpers (Helper)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open TemporalShiftSeriesComposition (make make_iff stored stored_iff verify verify_iff Frame
  combine stationary allocation_frame)
variable {S : Type} {sys : Machine S} {r : Realm} {s : Site} {w t u z h : World S}
  {f : Family} {i j a b : ObjectId} {x y : Payload} {d : Duration} {value : V}
  {strict helper sub first : Bool} {text : Text} {n : Int} {name : String}
open TemporalDurationString (Make Stored Ambient Expect Observed Converted)
open TemporalDurationOperand
variable {act : Action} {p : TemporalDurationOperand.Program}

open TemporalDurationGraphComposition (converted)

def count : Action → Nat
  | .copy => 2
  | .shift .. => 4

def offset : Action → Nat
  | .copy => 0
  | .shift .. => 1

theorem positions (done : Performed r d w act x i j t) :
    Frame w t (count act) ∧ i = w.heap.nodes.length + offset act ∧
      j = i + (offset act + 1) := by
  cases done with
  | copy made cloned =>
    obtain ⟨rfl,a⟩ := allocation_frame made
    obtain ⟨rfl,b⟩ := allocation_frame (converted cloned.conversion)
    exact ⟨combine a b,rfl,a.size⟩
  | shift _ _ one two _ _ _ _ cloned _ out _ _ _ _ =>
    have a := (allocation_frame one).2
    obtain ⟨rfl,b⟩ := allocation_frame two
    have c := (allocation_frame (converted cloned.conversion)).2
    obtain ⟨rfl,d'⟩ := allocation_frame out
    exact ⟨combine (combine a b) (combine c d'),a.size,(combine b c).size⟩

theorem frame (run : Executes strict helper r p w t) :
    Frame w t (count p.call) := by
  obtain ⟨_,_,_,_,_,_,made,_⟩ := (execution_iff.mp run).result
  exact (positions made).1

theorem post (run : Executes strict helper r p w t) (live : Ambient r p.call.site w)
    (ok : World.Coherent r.prototype w) :
    Ambient r p.call.site t ∧ World.Coherent r.prototype t ∧
    ∃ d x, Stored r t (w.heap.nodes.length + offset p.call) (.duration d) ∧
      Stored r t (w.heap.nodes.length + offset p.call + (offset p.call + 1)) x ∧
      Observed r p.call.site t (.object x)
        (.object (w.heap.nodes.length + offset p.call + (offset p.call + 1))) p.expected := by
  have proof := execution_iff.mp run
  obtain ⟨d,x,i,j,_,_,made,original,result,_,_,observation⟩ := proof.result
  obtain ⟨growth,first,last⟩ := positions made
  rw [← first,← last]
  exact ⟨live.keep growth.extendsHeap,proof.coherent ok,d,x,original,result,observation⟩

theorem unique (first : Executes strict helper r p w t) (second : Runs strict helper r p w u) :
    t = u := (Prod.mk.inj (Option.some.inj
      ((computed.mpr (execution_iff.mp first)).symm.trans (computed.mpr second)))).2

end JsProof.Test262.TemporalDurationOperandComposition
