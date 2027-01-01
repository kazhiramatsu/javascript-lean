import FlowTemporalWrongRows
import FlowTemporalWalkValues

/-!
Build the dense array, then use the common iterator plans to read every
row by position in the evolving heap. A failed attempt leaves the newly
allocated error object in that heap for the next attempt.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWrongComposition
open Objects Objects.Temporal TemporalWrong
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Part Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open Like (Target Route)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v opt : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j fn getter ctor : ObjectId} {a : Attempt}
  {strict dynamic enabled : Bool} {p : TemporalWrong.Program} {g : Group}
  {route : Route} {target : Target} {k : Part} {fields : List Part} {fault : Fault}
  {xs ys : List Attempt} {vs : List V} {rows : List Row} {label : Text}


open TemporalFutureComposition (Growth add array_growth)

def table (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : TemporalWrong.Program)
    (i fn : ObjectId) (dynamic : Bool) (g : Group) : Code S Unit :=
  (evaluate r g.rows).bind fun values =>
    TemporalWalk.over r (body strict r e p i fn dynamic g) values

theorem table_iff :
    Runs sys (table strict r e p i fn dynamic g) w () t ↔ Table strict r e p i fn dynamic g w t := by
  rw [table,Runs.bind_iff,Table]
  refine exists_congr fun values => exists_congr fun u => ?_
  rw [evaluate_iff,TemporalWalk.over_iff (rel:=Body strict r e p i fn dynamic g)
    (fun _ => body_iff) (fun ok => (body_growth ok).extendsHeap)]
  constructor
  · rintro ⟨eval,j,y,arr,walk⟩
    exact ⟨j,y,eval,arr,walk⟩
  · rintro ⟨j,y,eval,arr,walk⟩
    exact ⟨eval,j,y,arr,walk⟩

def tableCount (g : Group) := rowObjects g.rows + 1 + g.rows.length * cost g

theorem table_growth (ok : Table strict r e p i fn dynamic g w t) :
    Growth w t (tableCount g) (rowSymbols g.rows) := by
  obtain ⟨values,u,j,y,eval,array,all⟩ := ok
  obtain ⟨len,first⟩ := evaluate_growth eval
  have steps := TemporalNumericComposition.walk_growth (fun step => body_growth step) all
  rw [len] at steps
  exact add (add first (array_growth array)) steps

end JsProof.Test262.TemporalWrongComposition
