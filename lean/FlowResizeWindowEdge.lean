import FlowResizeWindowStore
import FlowLinearInputs

/-! Physical obligations for one command. A successful read cannot
change the auxiliary block. Only a successful save updates the map. -/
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

inductive Edge (vs : Views) (e : Element) (le : Bool) :
    World → Block → Action Query → World → Block → Prop where
  | change {env : Locals} {s : Buffer} {b : Block} {edit : Mutation} {d : Block} :
      ResizeAccess.Changed e le s b edit d →
      Edge vs e le (env,s) b (.mutate edit) (env,edit.apply s) d
  | save {env : Locals} {s : Buffer} {b : Block} {q : Query} :
      q.use = .save → env q.view = none →
      Accepted q (vs.get q.view) s e le b →
      Edge vs e le (env,s) b (.observe q)
        (install env q.view (binding q (vs.get q.view) s e b),s) b
  | lookup {env : Locals} {s : Buffer} {b : Block} {q : Query} {o : Output} :
      q.use = .savedValues → env q.view = some (.copy o) →
      o.resizable = false → Trace (compare le q.want) o () o →
      Edge vs e le (env,s) b (.observe q) (env,s) b
  | length {env : Locals} {s : Buffer} {b : Block} {q : Query} {r : Region} {n : Nat} :
      q.use = .savedLength n → env q.view = some (.view r) →
      (target r e b).length.getD 0 = n →
      Edge vs e le (env,s) b (.observe q) (env,s) b
  | caught {env : Locals} {s : Buffer} {b : Block} {q : Query} :
      q.use = .raises → Refused q (vs.get q.view) s e b →
      Edge vs e le (env,s) b (.observe q) (env,s) b
  | current {env : Locals} {s : Buffer} {b : Block} {q : Query} :
      q.use = .current → Accepted q (vs.get q.view) s e le b →
      Edge vs e le (env,s) b (.observe q) (env,s) b

theorem projects (ok : Edge vs e le w b cmd u d) :
    Runs machine (command vs e le b cmd) w () u := by
  cases ok with
  | change edit => exact mutate_ok edit
  | save use free call =>
    rw [command,observe,Runs.read_iff]
    dsimp only
    rw [use,free]
    exact require_iff.mpr ⟨rfl,Runs.bind_iff.mpr ⟨(),_,current_ok call,.write .done⟩⟩
  | lookup use found fixed seen =>
    rw [command,observe,Runs.read_iff]
    dsimp only
    rw [use,found]
    exact require_iff.mpr ⟨fixed,runAt_ok seen⟩
  | length use found size =>
    rw [command,observe,Runs.read_iff]
    dsimp only
    rw [use,found]
    exact require_iff.mpr ⟨size,.done⟩
  | caught use call =>
    rw [command,observe,Runs.read_iff]
    dsimp only
    rw [use]
    exact rejection_ok call
  | current use call =>
    rw [command,observe,Runs.read_iff]
    dsimp only
    rw [use]
    exact current_ok call

def model (vs : Views) (e : Element) (le : Bool) :
    Flow.Linear.Inputs.Model World Block (Action Query) where
  valid _ _ := True
  step := Edge vs e le
  code := command vs e le
  projects _ ran := ResizeWindow.projects ran

end JsProof.Test262.ResizeWindow
