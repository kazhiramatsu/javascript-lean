import FlowTemporalPairRows
import FlowTemporalTraverseArray

/-!
Compute a representative row from the actual stored dates and the
two object references. Allocate the sample arrays, then the row. All
three table identities are derived from the incoming heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPairComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalMatrix (Entry)
open TemporalPair (Sample Row Slot)
variable {x y : Sample} {q : Row} {s : Slot} {p : TemporalPair.Program}
  {outer : Env} {tag : Option Civil.System} {week first ym : Bool}
  {n k id : ObjectId} {vs : List V} {ks : List Key}

open TemporalDay (Extension same)
open TemporalPair (Stored)
variable {st : Store}

def arrayValue (r : Host) (vs : List V) (w : World S) :=
  w.push (TemporalChain.dense r.prior.host vs) none

def rowImage (strict : Bool) (r : Host) (c : Context) (e : Env) (st : Store)
    (q : Row) (w : World S) : Option (Entry Slot × World S) := do
  let .object i ← e.read (.script strict) q.first | none
  let .object j ← e.read (.script strict) q.second | none
  let v ← TemporalMove.storedDate st q.first
  let z ← TemporalMove.storedDate st q.second
  let u := arrayValue r (q.years.values c) w
  let m := arrayValue r (q.months.values c) u
  let item : Slot := ⟨q,i,j,v,z,w.heap.nodes.length,u.heap.nodes.length⟩
  return (⟨item,m.heap.nodes.length⟩, arrayValue r item.values m)

theorem row_exact (strict : Bool) (ready : TemporalMove.State r.prior c st e w a)
    (ok : q.check c st) :
    ∃ y t, rowImage strict r c e st q w = some (y,t) ∧
      Pass (writeRow r c e q y) w a t a ∧ w.extendsHeap t ∧ Stored r c a y t := by
  obtain ⟨v,z,left,right,good⟩ := TemporalPair.row ok
  obtain ⟨i,first,va,atI⟩ := ready.priorDate left
  obtain ⟨j,second,vb,atJ⟩ := ready.priorDate right
  let u := arrayValue r (q.years.values c) w
  let m := arrayValue r (q.months.values c) u
  let item : Slot := ⟨q,i,j,v,z,w.heap.nodes.length,u.heap.nodes.length⟩
  let y : Entry Slot := ⟨item,m.heap.nodes.length⟩
  have src : TemporalPair.Source r c item w a := ⟨va,vb,atI,atJ⟩
  have size : item.values.length ≤ Arrays.maxLength := (show 4 ≤ Arrays.maxLength by decide)
  have h := (canonical_array.mp (allocate r.prior w a (q.years.size c))).1
  have k := (canonical_array.mp (allocate r.prior u a (q.months.size c))).1
  have last := (canonical_array.mp (allocate r.prior m a size)).1
  have ut := World.append k.2.2 last.2.2
  have wt := World.append h.2.2 ut
  refine ⟨y,arrayValue r item.values m,?_,?_,wt,last.2.1,src.keep (same wt _),
    h.2.1.keep ut,k.2.1.keep last.2.2,good⟩
  · rw [rowImage,(first.read (.script strict)).1,(second.read (.script strict)).1,left,right]
    rfl
  · exact writeRow_iff.mpr ⟨⟨rfl,first,second,src,u,m,h,k,last⟩,rfl⟩

end JsProof.Test262.TemporalPairComposition
