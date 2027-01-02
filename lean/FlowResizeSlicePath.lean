import FlowResizeSliceIssue
import FlowLinearRoute

/-! A successful query and an expected TypeError both thread the
same updated source into the next command. The constructor choice
parameter does not change that source projection. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSlice
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {r : Region} {s : Buffer} {a : Span}
  {b t : Block} {n i : Nat} {h u : Bytes}
open TypedRABSlice (factory current verdict output Piece Query)
open TypedSpeciesComposition (returning returning_ok fire dispatches)
open TypedSpeciesDefault (fresh)
open TypedRABCallback (home selected)
open Objects.TypedArrays.Window (Invoked Transfer)
variable {d : Bool} {piece : Piece} {q : Query} {want : Option (List Values.Datum)}
  {xs ys : List Query}
open TypedResizeComposition (snapshot_iff)
open ResizeStable (validate_iff)
variable {f g : Frame}

def route (p : Piece) (e : Element) (le d : Bool) : Flow.Linear.Route.Model Frame Query where
  run := run p e d
  step x q y := y.1 = x.1.after p.edit.size ∧ Step p e le x.1 x.2 q y.2
  realizes := by
    rintro ⟨s,b⟩ q ⟨u,t⟩ ⟨eq,one⟩
    change u = s.after p.edit.size at eq
    cases eq
    exact run_step one d

def Path (p : Piece) (e : Element) (le : Bool) (f : Frame) (xs : List Query) (g : Frame) :=
  Flow.Linear.Route.Path (route p e le false) f xs g

theorem trace (path : Path piece e le f xs g) (d : Bool) :
    Trace (Flow.Series.compile (run piece e d) xs) f () g := by
  apply Flow.VM.execution_iff.mpr
  induction xs generalizing f with
  | nil => exact Flow.Series.empty.mpr (Flow.Linear.Route.nil.mp path)
  | cons q _ ih =>
    obtain ⟨⟨u,t⟩,⟨eq,one⟩,rest⟩ := Flow.Linear.Route.cons.mp path
    change u = f.1.after piece.edit.size at eq
    cases eq
    exact Flow.Series.cons.mpr ⟨_,run_step one d,ih rest⟩

theorem append :
    Path piece e le f (xs ++ ys) g ↔ ∃ u, Path piece e le f xs u ∧ Path piece e le u ys g :=
  Flow.Linear.Route.append

def Finished (p : Piece) (e : Element) (le : Bool) (s : Buffer) (b : Block) (xs : List Query) :=
  ∃ g, Path p e le (s,b) xs g ∧ g.2.size = p.finalSize*e.bytes

theorem steps_iff :
    Finished piece e le s b xs ↔ TypedRABSlice.Steps piece e le s b xs := by
  constructor
  · induction xs generalizing b s with
    | nil =>
      rintro ⟨g,path,size⟩
      cases Flow.Linear.Route.nil.mp path
      exact .done size
    | cons q tail ih =>
      rintro ⟨g,path,size⟩
      obtain ⟨⟨u,t⟩,⟨eq,one⟩,rest⟩ := Flow.Linear.Route.cons.mp path
      change u = s.after piece.edit.size at eq
      cases eq
      exact .next (snapshot_iff.mp one.input) (validate_iff.mp one.accepted)
        (ResizeSpan.effect_iff.mp one.effect) (observed_iff.mp one.result) one.reset
        (ih ⟨g,rest,size⟩)
  · intro h
    induction h with
    | done size => exact ⟨_,Flow.Linear.Route.nil.mpr rfl,size⟩
    | next input valid effect result reset _ ih =>
      obtain ⟨g,h,size⟩ := ih
      exact ⟨g,Flow.Linear.Route.cons.mpr ⟨_,⟨rfl,snapshot_iff.mpr input,validate_iff.mpr valid,
        ResizeSpan.effect_iff.mpr effect,observed_iff.mpr result,reset⟩,h⟩,size⟩

end JsProof.Test262.ResizeSlice
