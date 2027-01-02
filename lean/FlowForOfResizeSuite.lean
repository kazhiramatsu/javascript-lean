import FlowForOfResizePhysical

/-!
A shared slot is threaded through the ordered list of calls. Splitting
the list preserves the precise join store. For every fixed byte order
the suite starts by creating the seed and computes all subsequent
results, with no proposed buffer or expected result passed into it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfResizeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Objects.Resizable (Block)
open ForOf (Scalar Exit Pull Final)
open ForOf.Resize (Scenario start due completion)
open ForOfComposition (Execution Models Actions execute execute_eq)
variable {p : Scenario} {s t : World} {e : Element} {b k : Block}
  {n i : Nat} {r : Final World} {le : Bool}
open ForOf.Resize (Visits Ready Effect Seed initial array scalar load observed)
open TypedResizeComposition (adjust adjust_iff)
open TypedArrayResize (format)
open ForOf.Resize (check checkAt accepted Measured Confirmed constructors kinds)
variable {ps : ForOf.Resize.Program}

open Objects.DataViews (zeros)
variable {qs : ForOf.Resize.Program}

def exercise (e : Element) (le : Bool) (p : Scenario) : Code Block Unit :=
  (isolate () (evaluate p e)).bind fun result =>
    (physical p e le result.1.state).bind fun _ =>
      (isolate () (observe p result.1)).bind fun _ => .done ()

theorem exercise_iff {h u : Bytes} (built : Trace (seed e le 10) h () u) :
    Trace (exercise e le p) (initial e u) () k ↔
      Trace (step p e) () () () ∧ initial e u = k := by
  rw [exercise,bind_iff]
  constructor
  · rintro ⟨⟨r,⟨⟩⟩,_,eval,more⟩
    obtain ⟨ran,rfl⟩ := isolate_trace.mp eval
    obtain ⟨_,bytes,rest⟩ := then_iff.mp more
    obtain ⟨⟨⟨⟩,⟨⟩⟩,_,test,last⟩ := bind_iff.mp rest
    obtain ⟨seen,rfl⟩ := isolate_trace.mp test
    exact ⟨bind_iff.mpr ⟨_,_,ran,seen⟩,(physical_preserves bytes).trans (done_iff.mp last).2⟩
  · rintro ⟨tr,rfl⟩
    obtain ⟨r,_,ran,seen,proof,_⟩ := measured tr
    exact ⟨(r,()),_,isolate_trace.mpr ⟨ran,rfl⟩,
      then_iff.mpr ⟨_,physical_trace proof built,
        bind_iff.mpr ⟨((),()),_,isolate_trace.mpr ⟨seen,rfl⟩,done_iff.mpr ⟨rfl,rfl⟩⟩⟩⟩

def calls (e : Element) (le : Bool) := Flow.Series.compile (exercise e le)

theorem append :
    Trace (calls e le (ps ++ qs)) b () k ↔
      ∃ m, Trace (calls e le ps) b () m ∧ Trace (calls e le qs) m () k :=
  Flow.Series.trace_append

theorem calls_iff {h u : Bytes} (built : Trace (seed e le 10) h () u) :
    Trace (calls e le ps) (initial e u) () k ↔
      (∀ p ∈ ps, Trace (step p e) () () ()) ∧ initial e u = k := by
  induction ps with
  | nil =>
    rw [calls,Flow.Series.compile,done_iff]
    exact and_congr ⟨(fun _ _ mem => nomatch mem),fun _ => rfl⟩ Iff.rfl
  | cons p ps ih =>
    rw [calls,Flow.Series.compile,then_iff]
    constructor
    · rintro ⟨_,first,tail⟩
      obtain ⟨head,rfl⟩ := (exercise_iff built).mp first
      obtain ⟨rest,eq⟩ := ih.mp tail
      refine ⟨?_,eq⟩
      intro x mem
      cases mem with
      | head => exact head
      | tail _ hx => exact rest x hx
    · rintro ⟨each,rfl⟩
      exact ⟨_,(exercise_iff built).mpr ⟨each _ (.head _),rfl⟩,
        ih.mpr ⟨fun x hx => each x (.tail _ hx),rfl⟩⟩

def suite (ps : ForOf.Resize.Program) (le : Bool) (e : Element) : Query.Op Unit :=
  (isolate zeros (seed e le 10)).bind fun pair =>
    (isolate (initial e pair.2) (calls e le ps)).bind fun _ => .done ()

theorem suite_iff :
    Trace (suite ps le e) () () () ↔ ∀ p ∈ ps, Trace (step p e) () () () := by
  rw [suite,bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,u⟩,⟨⟩,writes,more⟩
    obtain ⟨⟨⟨⟩,k⟩,⟨⟩,actual,_⟩ := bind_iff.mp more
    exact ((calls_iff (isolate_trace.mp writes).1).mp (isolate_trace.mp actual).1).1
  · intro all
    obtain ⟨u,writes,_⟩ := seeded e le zeros (Nat.le_refl 10)
    exact ⟨((),u),_,isolate_trace.mpr ⟨writes,rfl⟩,bind_iff.mpr
      ⟨((),initial e u),_,isolate_trace.mpr ⟨(calls_iff writes).mpr ⟨all,rfl⟩,rfl⟩,
        done_iff.mpr ⟨rfl,rfl⟩⟩⟩

end JsProof.Test262.ForOfResizeComposition
