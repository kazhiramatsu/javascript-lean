import FlowResizeLocateDispatch
import Test262TypedRABProbe

/-! The current receiver determines the entry of the typed search
table. The invocation runs only after lookup. The visible image and
the search evidence agree for all reachable probes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeProbe
open IteratorResize (Image Region owner extent)
open IteratorSearch (Case Edit argument entry update)
open IteratorResizeCallback (Memory)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Method truncate)
open Objects.TypedArrays.Search (Input Backing Invoked)
open Flow.Linear (Code machine effect require require_iff isolate ask ask_iff)
open Flow (Runs)
open TypedSearchComposition (invoke OffsetPlan Snapshots)
open DataViewFlow (Trace)
variable {e : Element} {le last : Bool} {before after b : Block} {r : Region}
  {c : Case} {h t : Memory} {a : Edit} {m : Method}
open TypedRABLocate (method)
open TypedRangeComposition (member Linked)
variable {S A : Type} {d : Backing S A} {p : Input S} {s u : S}
  {index : OffsetPlan S} {answer : TypedSearchComposition.Answer}

def slot (m : Method) := method (.search m none none .undef)

def Bound (r : Region) (e : Element) (b : Block) (m : Method) :=
  Linked (slot m).key (slot m) ⟨e,r.offset * e.bytes,r.count⟩ (.live b.size)

theorem member_iff :
    (Trace (member (slot m).key (slot m) e) () () () ∧ Bound r e b m) ↔
      TypedRABProbe.dispatch m r e b :=
  TypedRangeComposition.member_iff (name:=(slot m).key) (m:=slot m)
    (l:=⟨e,r.offset * e.bytes,r.count⟩) (cap:=.live b.size)

def call (e : Element) (d : Backing S A) (p : Input S) (index : OffsetPlan S) :=
  ask (member (slot p.method).key (slot p.method) e) fun _ => invoke d p index

def Observed (r : Region) (e : Element) (b : Block) (d : Backing S A)
    (p : Input S) (index : OffsetPlan S) (s : S) (answer : TypedSearchComposition.Answer) (u : S) :=
  Bound r e b p.method ∧ Snapshots d p s ∧ Trace (call e d p index) s answer u

theorem observed_iff (convert : effect index s = some (p.convert s)) :
    Observed r e b d p index s answer u ↔
      TypedRABProbe.dispatch p.method r e b ∧ Invoked d p s (answer,u) := by
  constructor
  · rintro ⟨linked,snap,ran⟩
    obtain ⟨⟨⟩,get,run⟩ := ask_iff.mp (Flow.VM.execution_iff.mp ran)
    exact ⟨member_iff.mp ⟨get,linked⟩,
      (TypedSearchComposition.invoke_iff convert).mp ⟨snap,Flow.VM.execution_iff.mpr run⟩⟩
  · rintro ⟨found,execution⟩
    obtain ⟨get,bound⟩ := member_iff.mpr found
    obtain ⟨snap,run⟩ := (TypedSearchComposition.invoke_iff convert).mpr execution
    exact ⟨bound,snap,Flow.VM.execution_iff.mpr
      (ask_iff.mpr ⟨(),get,Flow.VM.execution_iff.mp run⟩)⟩

end JsProof.Test262.ResizeProbe
