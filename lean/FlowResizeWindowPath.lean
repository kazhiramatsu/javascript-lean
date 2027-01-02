import FlowResizeWindowEdge

/-! Append or split at any command boundary while preserving both the
block and all saved values. Check the final image in either direction. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeWindow
open IteratorResize (Buffer Image Region Name extent)
open IteratorRegrow (Views)
open TypedRABWindow (Query Output cut target request initial output sub)
open TypedRABCallback (home selected source)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span Method)
open Objects.Resizable (Block)
open Values (Datum)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le derived : Bool} {r : Region} {s t : Buffer}
  {b d : Block} {a : Span} {q : Query} {vs : Views} {m : Method}
open IteratorStable (Action Mutation)
open TypedRABWindow (Locals install binding Binding)
open Flow.Linear (isolate)
variable {env : Locals} {n : Nat} {o : Output} {cmd : Action Query}
  {edit : Mutation} {xs ys : List (Action Query)} {w u : World}
open TypedResizeComposition (snapshot snapshot_iff)
open TypedRABWindow (Steps)

def Route (vs : Views) (e : Element) (le : Bool) :=
  Flow.Linear.Inputs.Path (model vs e le)

theorem append :
    Route vs e le w b (xs ++ ys) u d ↔
      ∃ mid block, Route vs e le w b xs mid block ∧ Route vs e le mid block ys u d :=
  Flow.Linear.Inputs.append

def Finished (vs : Views) (e : Element) (le : Bool) (w : World) (b : Block)
    (xs : List (Action Query)) :=
  ∃ u d, Route vs e le w b xs u d ∧ Trace (snapshot e le u.2 d) () () ()

theorem steps_iff :
    Finished vs e le (env,s) b xs ↔ Steps vs e le env s b xs := by
  constructor
  · induction xs generalizing env s b with
    | nil =>
      rintro ⟨u,d,path,endImage⟩
      obtain ⟨_,rfl,rfl⟩ := Flow.Linear.Inputs.nil.mp path
      exact .done (snapshot_iff.mp endImage)
    | cons cmd tail ih =>
      rintro ⟨u,d,path,endImage⟩
      obtain ⟨_,v,c,first,more⟩ := Flow.Linear.Inputs.cons.mp path
      change Edge vs e le (env,s) b cmd v c at first
      cases first with
      | change write => exact .change (ResizeAccess.changed_iff.mp write) (ih ⟨u,d,more,endImage⟩)
      | save use free ok =>
        exact .save use free (accepted_iff.mp ok) (ih ⟨u,d,more,endImage⟩)
      | lookup use found fixed seen =>
        exact .lookup use found fixed (compare_iff.mp seen) (ih ⟨u,d,more,endImage⟩)
      | length use found size => exact .length use found size (ih ⟨u,d,more,endImage⟩)
      | caught use bad => exact .caught use (refused_iff.mp bad) (ih ⟨u,d,more,endImage⟩)
      | current use ok => exact .current use (accepted_iff.mp ok) (ih ⟨u,d,more,endImage⟩)
  · intro old
    induction old with
    | done image =>
      exact ⟨_,_,Flow.Linear.Inputs.nil.mpr ⟨True.intro,rfl,rfl⟩,snapshot_iff.mpr image⟩
    | change write _ ih =>
      obtain ⟨u,d,more,im⟩ := ih
      exact ⟨u,d,Flow.Linear.Inputs.cons.mpr ⟨True.intro,_,_,
        Edge.change (ResizeAccess.changed_iff.mpr write),more⟩,im⟩
    | save use free ok _ ih =>
      obtain ⟨u,d,more,im⟩ := ih
      exact ⟨u,d,Flow.Linear.Inputs.cons.mpr ⟨True.intro,_,_,
        Edge.save use free (accepted_iff.mpr ok),more⟩,im⟩
    | lookup use found fixed seen _ ih =>
      obtain ⟨u,d,more,im⟩ := ih
      exact ⟨u,d,Flow.Linear.Inputs.cons.mpr ⟨True.intro,_,_,
        Edge.lookup use found fixed (compare_iff.mpr seen),more⟩,im⟩
    | length use found size _ ih =>
      obtain ⟨u,d,more,im⟩ := ih
      exact ⟨u,d,Flow.Linear.Inputs.cons.mpr ⟨True.intro,_,_,
        Edge.length use found size,more⟩,im⟩
    | caught use bad _ ih =>
      obtain ⟨u,d,more,im⟩ := ih
      exact ⟨u,d,Flow.Linear.Inputs.cons.mpr ⟨True.intro,_,_,
        Edge.caught use (refused_iff.mpr bad),more⟩,im⟩
    | current use ok _ ih =>
      obtain ⟨u,d,more,im⟩ := ih
      exact ⟨u,d,Flow.Linear.Inputs.cons.mpr ⟨True.intro,_,_,
        Edge.current use (accepted_iff.mpr ok),more⟩,im⟩

end JsProof.Test262.ResizeWindow
