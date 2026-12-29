import Test262TemporalMatrixEval
import Test262TemporalBoundaryNext
import ObjectAssignmentClose

/-!
A fixed-size pattern stops after the final value and closes its
iterator. The return method is absent all the way up the chain. The
rest pattern instead consumes the terminal iterator result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrix
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State storedDate Scope)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

open Assignment.Closing (returnKey Hooks Closed)
open TemporalDistance.Example (world realm)

structure Ready (r : Host) (p : Params) (w : World S) : Prop where
  methods : TemporalBoundary.Dense.Methods r.prior w
  live : Live r p w
  room : ∃ o, w.heap.node 2 = some o
  clean : ∃ x y, w.heap.node r.iterProto = some x ∧ x.own returnKey = none ∧
    x.prototype = some r.objectProto ∧ w.heap.node r.objectProto = some y ∧
    y.own returnKey = none ∧ y.prototype = none

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Case} {q : Row}
  {strict : Bool} {p : Program}

theorem Ready.keep {params : Params} (h : Ready r params w) (ex : w.extendsHeap t) :
    Ready r params t := by
  obtain ⟨x,y,first,one,parent,last,missing,root⟩ := h.clean
  obtain ⟨o,node⟩ := h.room
  exact ⟨h.methods.keep ex,h.live.keep ex,⟨o,(ex.2 _ _ node).1⟩,
    x,y,(ex.2 _ _ first).1,one,parent,(ex.2 _ _ last).1,missing,root⟩

theorem available (p : Params) : Ready realm p (world p) :=
  ⟨⟨⟨TemporalDistance.Example.arrayProto,rfl,Object.own_put ..⟩,
    ⟨TemporalInvalid.Example.box _ _,rfl,Object.own_put ..⟩,rfl,rfl⟩,TemporalDistance.Example.live _,
    ⟨TemporalDistance.Example.arrayProto,rfl⟩,
    TemporalInvalid.Example.box "next" 20,{},rfl,rfl,rfl,rfl,rfl,rfl⟩

def Closes (w : World S) (i : ObjectId) :=
  ∀ (hooks : Hooks S) (v : V), Closed hooks w.heap i (.normal v) (.normal v,w.heap)

theorem close {params : Params} (h : Ready r params w)
    (node : w.heap.node i = some {prototype := some r.iterProto}) : Closes w i := by
  intro hooks v
  obtain ⟨x,y,first,one,parent,last,missing,root⟩ := h.clean
  obtain ⟨o,here⟩ := h.room
  have enough : 3 ≤ w.heap.nodes.length := Heap.node_lt here
  have visit : Search w.heap i returnKey 3 none :=
    .parent node rfl rfl (.parent first one parent (.missing last missing root))
  have search := visit.pad (w.heap.nodes.length - 3)
  rw [Nat.add_sub_of_le enough] at search
  exact ⟨(.normal .undef,w.heap),⟨_,search,Objects.Read.absent⟩,rfl⟩

end JsProof.Test262.TemporalMatrix
