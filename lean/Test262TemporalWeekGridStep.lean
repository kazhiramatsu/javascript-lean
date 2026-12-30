import Test262TemporalWeekGridConvert

/-!
Get starts at the fresh object, uses the inherited accessor and returns its exact scalar. The incoming heap survives every source conversion and allocation.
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

def BoundRow (s : Bool) (i : ObjectId) : Name → Prop
  | .inline => True
  | .fixed name => Bound s name (.object i)
  | .globalVar _ => ∀ g prev, TemporalDayEdge.Written s g prev i

theorem boundRow (s : Bool) (i : ObjectId) (name : Name) : BoundRow s i name := by
  cases name with
  | inline => trivial
  | fixed => exact bound _ _ _
  | globalVar => exact fun _ _ => TemporalDayEdge.written _ _ _ _

structure Step (strict : Bool) (r : Realm) (e : Extra) (s : Site) (a : Row)
    (w t : World S) (i : ObjectId) : Prop where
  site : a.site = s
  allocated : ∃ u v y, Converted a.receiver.input v ∧ Origin a.receiver.utc v y ∧
    Before strict r e a.receiver v w u ∧ u.create r.proto y = some (i,t) ∧
    World.Created u r.proto y i t ∧ Projection.read y s.field = some a.expected ∧
    (a.render = true → ∃ text, Render.encode .auto y = some text) ∧
    ∀ expr, a.binding = .globalVar expr → ∃ ns, y = .zonedUTC ns ∧ TemporalDayEdge.Evaluates expr ns
  binding : BoundRow strict i a.binding
  read : Obtained r s t i a.expected
  exact : a.expected.Exact
  fresh : w.heap.node i = none
  ext : w.extendsHeap t

theorem step (strict : Bool) (home : Home r e s w) (ok : Valid s a) :
    ∃ i t, Step strict r e s a w t i := by
  obtain ⟨v,y,old,form,good,read,fmt,expression⟩ := ok.source
  have same : a.receiver.family = s.family := congrArg Site.family ok.site
  obtain ⟨u,start,wu⟩ := before strict home old form same
  obtain ⟨i,t,create,made⟩ := World.created u r.proto good
  have wt := World.append wu made.2.2.2.2.2.2
  have got := TemporalAccessor.obtained (home.live.later wt) made
    ((Origin.family form old).trans same) read
  refine ⟨_,_,ok.site,⟨_,_,_,old,form,start,create,made,read,fmt,expression⟩,boundRow _ _ _,got,ok.exact,?_,wt⟩
  cases atStart : w.heap.node i with
  | none => rfl
  | some obj =>
    have bad := (wu.2 _ _ atStart).1
    rw [made.2.1] at bad
    cases bad

end JsProof.Test262.TemporalWeekGrid
