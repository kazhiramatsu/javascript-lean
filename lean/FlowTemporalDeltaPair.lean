import FlowTemporalDeltaTriple
import FlowTemporalTablesRun

/-!
The two calls in a row use opposite receiver/argument orders. Since
starts from the second binding and Until from the first. The second
invocation runs on the resulting heap, even when both payloads agree.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDeltaComposition
open Objects Objects.Temporal TemporalWorld TemporalDelta
open GeneratorMeta (V key ascii)
open TemporalInvalid (Site Live Ready)
open TemporalRound (Point Held Created Args)
open TemporalConstruct (Literal)
open Values (Text)
open Rounding (Mode)
open Flow (Runs)
variable {S : Type} {w u v t z : World S} {r : TemporalInvalid.Realm}
  {strict since hours : Bool} {p : TemporalDelta.Program}
  {sys : Machine S} {i j k : ObjectId} {a b : Point}
  {m : Mode} {x : Text} {xs ys : List Literal} {d : Duration} {row : Row}

def bothWays (strict since hours : Bool) (m : Mode) (r : TemporalInvalid.Realm)
    (a b : Point) (i j : ObjectId) (row : Row) : Code S Unit :=
  seq (method strict since hours m r a b i j row.unit row.forward)
    (method strict since hours m r b a j i row.unit row.backward)

theorem both_iff :
    Runs sys (bothWays strict since hours m r a b i j row) w () t ↔
    Two strict since hours m r a b i j row w t := by
  rw [bothWays,seq_iff,Two]
  exact exists_congr fun _ => and_congr call_iff call_iff

def iterateRow (strict since hours : Bool) (m : Mode) (r : TemporalInvalid.Realm)
    (a b : Point) (i j : ObjectId) (row : Row) : Code S Unit :=
  if since then bothWays strict since hours m r b a j i row
    else bothWays strict since hours m r a b i j row

theorem iterate_iff :
    Runs sys (iterateRow strict since hours m r a b i j row) w () t ↔
    Iterate strict since hours m r a b i j row w t := by
  cases since <;> exact both_iff

theorem two_size (run : Two strict since hours m r a b i j row w t) :
    w.extendsHeap t ∧ t.heap.nodes.length = w.heap.nodes.length + 6 ∧ t.symbol = w.symbol := by
  obtain ⟨mid,left,right⟩ := run
  obtain ⟨first,f,s,_⟩ := order left
  obtain ⟨second,g,h,_⟩ := order right
  exact ⟨World.append first second,g.trans (congrArg (· + 3) f),h.trans s⟩

theorem iterate_size (run : Iterate strict since hours m r a b i j row w t) :
    w.extendsHeap t ∧ t.heap.nodes.length = w.heap.nodes.length + 6 ∧ t.symbol = w.symbol := by
  cases since <;> exact two_size run

def runTable (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalDelta.Program)
    (a b : Point) (m : Mode) (i j : ObjectId) : Code S Unit :=
  TemporalTables.compile r (entry r) checkEntry
    (iterateRow strict p.since p.hours m r a b i j) p.rows

abbrev RanTable (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalDelta.Program)
    (a b : Point) (m : Mode) (i j : ObjectId) (w t : World S) :=
  TemporalRound.Table r (write r) seen (Iterate strict p.since p.hours m r a b i j) p.rows w t

theorem table_iff :
    Runs sys (runTable strict r p a b m i j) w () t ↔ RanTable strict r p a b m i j w t :=
  TemporalTables.table_iff make_entry_iff check_entry_iff iterate_iff

theorem table_extends (run : RanTable strict r p a b m i j w t) : w.extendsHeap t :=
  TemporalTables.preserves entry_keeps (fun h => (iterate_size h).1) run

end JsProof.Test262.TemporalDeltaComposition
