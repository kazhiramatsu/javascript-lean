import Test262ModuleImportValuesSyntax

/-!
Run the imported source as the root of an independent module graph,
using the top-level await machine. The caller is suspended throughout
this computation. Read each asserted property through ResolveExport
and GetBindingValue on the final store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModuleImportValues
open Values ModuleTree

def execute (s : Source) : Option World :=
  drive (context s []) (s.body.length * 4 + 4) (initial [s])

def clean (s : Source) (w : World) : Bool :=
  s.hasTLA && Read.shape s &&
  decide (Modules.link (database [s]) s.name = some .ready) &&
  decide (ModuleLive.resolve (database [s]) s.name "then" = some .absent) &&
  closed [s] w && !w.failed && w.reports.isEmpty && w.checks.isEmpty

structure Finishes (s : Source) (w : World) : Prop where
  asynchronous : s.hasTLA = true
  noImports : s.requests = []
  pure : ∀ i ∈ s.body, Read.pureBody i = true
  linked : Modules.Links (database [s]) s.name .ready
  nonthenable : Modules.Resolves (database [s]) (.query [] ⟨s.name,"then"⟩) .absent
  execution : Drives (context s []) (initial [s]) w
  once : Modules.distinct w.started = true ∧ Modules.distinct w.finished = true
  active : s.name ∈ w.started ∧ s.name ∈ w.finished
  quiet : w.pending = [] ∧ w.engine.queue = [] ∧ w.engine.unhandled = []
  delivered : w.engine.lookup 0 = some (.settled ModuleAsync.normal)
  succeeds : w.failed = false ∧ w.reports = [] ∧ w.checks = []

theorem finished {s w} (ran : execute s = some w) (ok : clean s w = true) : Finishes s w := by
  simp only [clean,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨awaits,scope⟩,link⟩,access⟩,endState⟩,failed⟩,reports⟩,checks⟩ := ok
  have shape := Read.shape_ok scope
  simp only [closed,Bool.and_eq_true,List.isEmpty_iff] at endState
  obtain ⟨⟨⟨⟨⟨⟨pending,queue⟩,errors⟩,settled⟩,first⟩,last⟩,each⟩ := endState
  obtain ⟨started,done⟩ := Bool.and_eq_true_iff.mp (all_checked each s (.head []))
  exact ⟨awaits,shape.1,shape.2,Modules.link_sound link,Modules.resolve_sound access,driven ran,
    ⟨first,last⟩,⟨(includes_iff _ _).mp started,(includes_iff _ _).mp done⟩,
    ⟨pending,queue,errors⟩,delivered_ok settled,failed,reports,checks⟩

def field (s : Source) (w : World) (key : String) (v : Datum) : Bool :=
  match ModuleLive.resolve (database [s]) s.name key with
  | some (.found ref) =>
    match read w ref with
    | some (.scalar d) => Harness.same d v
    | _ => false
  | _ => false

def ReadsValue (s : Source) (w : World) (key : String) (v : Datum) : Prop :=
  ∃ ref, Modules.Resolves (database [s]) (.query [] ⟨s.name,key⟩) (.found ref) ∧
    read w ref = some (.scalar v)

theorem field_ok {s w key v} (ok : field s w key v = true) : ReadsValue s w key v := by
  unfold field at ok
  split at ok
  next ref found =>
    split at ok
    next d value =>
      cases (Harness.same_iff d v).mp ok
      exact ⟨ref,Modules.resolve_sound found,value⟩
    next => contradiction
  next => contradiction

theorem ReadsValue.unique {s w key a b} (x : ReadsValue s w key a)
    (y : ReadsValue s w key b) : a = b := by
  obtain ⟨r,p,u⟩ := x
  obtain ⟨t,q,v⟩ := y
  cases p.unique q
  cases u.symm.trans v
  rfl

end JsProof.Test262.ModuleImportValues
