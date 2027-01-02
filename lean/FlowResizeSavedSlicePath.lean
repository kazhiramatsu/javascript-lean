import FlowResizeSavedSliceEdge

/-! The physical block follows each edge. Slice freshness and vacancy
are checked when needed. No intermediate heap image is postulated
for a lookup that touches only the saved result. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RetainedSlice
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open IteratorResizeCallback (Memory)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorSavedSlice (Query Saved install)
open IteratorStable (Action Mutation empty)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open Flow.Linear (isolate isolate_iff)
open TypedResizeComposition (snapshot snapshot_iff)
open BorrowedSlice (Measured measured_iff Probe probe_iff invoke invoked_iff compare_iff)
variable {e : Element} {le : Bool} {table : Views} {env : Saved} {s : Buffer}
  {b t : Block} {q : Query} {i : Nat} {h : Memory} {edit : Mutation}
  {op : Action Query} {ops more : List (Action Query)}
variable {p u : World}

def schedule (table : Views) (e : Element) (le : Bool) : Flow.Linear.Paired.Program World Block (Action Query) where
  valid _ _ := True
  step p b := Edge table e le p.1 p.2 b
  code := command table e
  projects _ h := execute h

def Path (table : Views) (e : Element) (le : Bool) :=
  Flow.Linear.Paired.Path (schedule table e le)

theorem trace (path : Path table e le p b ops u t) :
    Trace (Flow.Series.compile (command table e) ops) p () u :=
  Flow.Linear.Paired.trace path

theorem append : Path table e le p b (ops ++ more) u t ↔
    ∃ mid d, Path table e le p b ops mid d ∧ Path table e le mid d more u t :=
  Flow.Linear.Paired.append

theorem saved {key : Name} (prior : p.1 key = some (i,h))
    (path : Path table e le p b ops u t) : u.1 key = some (i,h) := by
  induction ops generalizing p b with
  | nil => obtain ⟨_,rfl,_⟩ := path; exact prior
  | cons op tail ih =>
    obtain ⟨_,next,d,first,rest⟩ := path
    exact ih (retained prior first) rest

def Finished (table : Views) (e : Element) (le : Bool)
    (env : Saved) (s : Buffer) (b : Block) (ops : List (Action Query)) :=
  ∃ u t, Path table e le (env,s) b ops u t ∧ Trace (snapshot e le u.2 t) () () ()

end JsProof.Test262.RetainedSlice
