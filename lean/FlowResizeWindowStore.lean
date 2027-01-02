import FlowResizeWindowPass
import FlowTypedRABSequenceMutate

/-! The VM retains both the bindings and the logical buffer. A saved
copy holds a fixed output, whereas a saved view must measure its
current length against the incoming block. -/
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
abbrev World := Locals × Buffer
variable {env : Locals} {n : Nat} {o : Output} {cmd : Action Query}
  {edit : Mutation} {xs ys : List (Action Query)} {w u : World}
open TypedResizeComposition (adjust)

def mutate (e : Element) (b : Block) (edit : Mutation) : Code World Unit :=
  .read fun z => match edit with
    | .resize n => (isolate b (adjust 0 (n*e.bytes) true)).bind fun result =>
      require (result.1 = true) <| .write (z.1,z.2.after n) (.done ())
    | .fill w =>
      (isolate z.2 (ResizeSequence.fill w.rule w.start (w.size z.2))).bind fun result =>
        .write (z.1,result.2) (.done ())

theorem mutate_ok (ok : ResizeAccess.Changed e le s b edit d) :
    Runs machine (mutate e b edit) (env,s) () (env,edit.apply s) := by
  cases edit with
  | resize n =>
    exact .read (Runs.bind_iff.mpr ⟨(true,d),(env,s),
      Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ok,rfl⟩,
      require_iff.mpr ⟨rfl,.write .done⟩⟩)
  | fill w =>
    exact .read (Runs.bind_iff.mpr ⟨((),w.rule.write w.start (w.size s) s),(env,s),
      Flow.Linear.isolate_iff.mpr ⟨ResizeSequence.fills ok,rfl⟩,.write .done⟩)

def observe (vs : Views) (e : Element) (le : Bool) (b : Block) (q : Query) : Code World Unit :=
  .read fun z =>
    let r := vs.get q.view
    let here := z.1 q.view
    match q.use with
    | .current => current q r z.2 e le b
    | .raises => rejection q r z.2 e b
    | .save => require (here.isNone = true) <|
      (current q r z.2 e le b).bind fun _ =>
        .write (install z.1 q.view (binding q r z.2 e b),z.2) (.done ())
    | .savedValues => match here with
      | some (.copy o) => require (o.resizable = false) (runAt o (compare le q.want))
      | _ => .blocked "no saved copy"
    | .savedLength n => match here with
      | some (.view saved) => require ((target saved e b).length.getD 0 = n) (.done ())
      | _ => .blocked "no saved view"

def command (vs : Views) (e : Element) (le : Bool) (b : Block) : Action Query → Code World Unit
  | .mutate edit => mutate e b edit
  | .observe q => observe vs e le b q

end JsProof.Test262.ResizeWindow
