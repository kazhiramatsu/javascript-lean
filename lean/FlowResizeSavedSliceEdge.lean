import FlowResizeSavedSliceObserve

/-! A write or resize affects the source only. A fresh slice is
checked immediately. Save commits the returned heap exactly once. -/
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

def mutate (edit : Mutation) : Code World Unit :=
  .read fun p =>
    match edit with
    | .resize n => .write (p.1,p.2.after n) (.done ())
    | .fill w =>
      (isolate p.2 (ResizeSequence.fill w.rule w.start (w.size p.2))).bind fun result =>
        .write (p.1,result.2) (.done ())

theorem mutate_ok (got : ResizeAccess.Changed e le s b edit t) :
    Runs machine (mutate edit) (env,s) () (env,edit.apply s) := by
  cases edit with
  | resize => exact .read (.write .done)
  | fill w => exact .read (Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr
      ⟨ResizeSequence.fills got,rfl⟩,.write .done⟩)

def command (table : Views) (e : Element) : Action Query → Code World Unit
  | .mutate op => mutate op
  | .observe q => check table e q

inductive Edge (table : Views) (e : Element) (le : Bool) (env : Saved) (s : Buffer) (b : Block) :
    Action Query → World → Block → Prop where
  | change {edit : Mutation} {t : Block} : ResizeAccess.Changed e le s b edit t →
      Edge table e le env s b (.mutate edit) (env,edit.apply s) t
  | save {q : Query} {i : Nat} {h : Memory} :
      q.use = .save → env q.view = none → Taken table e le s b q i h →
      Edge table e le env s b (.observe q) (install env q.view (i,h),s) b
  | fresh {q : Query} {i : Nat} {h : Memory} :
      q.use = .current → Taken table e le s b q i h →
      Edge table e le env s b (.observe q) (env,s) b
  | lookup {q : Query} {i : Nat} {h : Memory} :
      q.use = .lookup → env q.view = some (i,h) → Trace (BorrowedSlice.compare i q.want) h () h →
      Edge table e le env s b (.observe q) (env,s) b

theorem execute (edge : Edge table e le env s b op u t) :
    Runs machine (command table e op) (env,s) () u := by
  cases edge with
  | change got => exact mutate_ok got
  | save kind empty result => exact save kind empty result
  | fresh kind result => exact current kind result
  | lookup kind stored read =>
    exact (lookup kind stored).mpr (compare_iff.mp (Flow.VM.execution_iff.mp read)).1

theorem retained {key : Name} (prior : env key = some (i,h))
    (edge : Edge table e le env s b op u t) : u.1 key = some (i,h) := by
  cases edge with
  | change | fresh | lookup => exact prior
  | @save q _ _ _ vacant _ =>
    have apart : key ≠ q.view := by
      intro eq
      rw [eq,vacant] at prior;cases prior
    dsimp only
    rw [install,ite_eq_right apart]
    exact prior

end JsProof.Test262.RetainedSlice
