import JModelModuleLogic
import JModelModuleRead
import JModelModuleOrderResults

/-!
Both editions read one graph, resolve the same cells and begin with
the same initialized promise world. Each has its own FIFO job sequence
and terminal state. The rejection case records an edition diagnostic.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.OrderFile

attribute [local congr] ModuleLogic.witness
open Test262 Test262.ModuleOrder
open Flow (System)

variable {W Q R : Type} {sys : System W Q R} {s : W}
  {fs : List Modules.File} {g : ModuleOrder.Graph} {p : Setup}

def Source (sys : System W Q R) (s : W) (f : Modules.File) (u : ModuleOrder.Source) :=
  Modules.fileFormat f.name = some .javascript ∧ u.name = f.name ∧
    ModuleRead.Read sys (fun ts => Read.instructions (ts.length+1) ts) f s (u.requests,u.body) s ∧
    Modules.admissible u.info = true

theorem source_iff {f u} : Source sys s f u ↔ ModuleOrder.Parsed f u := by
  rw [Source,ModuleRead.read_iff,and_iff_left rfl]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.format,h.identical,h.grammar,h.admissible⟩⟩

inductive Sources (sys : System W Q R) (s : W) :
    List Modules.File → ModuleOrder.Graph → Prop where
  | nil : Sources sys s [] []
  | cons : Source sys s f u → Sources sys s files us → Sources sys s (f::files) (u::us)

theorem sources_iff : Sources sys s fs g ↔ ModuleOrder.Reads fs g := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons first _ ih => exact .cons (source_iff.mp first) ih
  · intro h
    induction h with
    | nil => exact .nil
    | cons first _ ih => exact .cons (source_iff.mpr first) ih

def SetupFrom (sys : System W Q R) (s : W) (fs : List Modules.File) (p : Setup) :=
  ∃ root rest, Sources sys s fs (root::rest) ∧ ModuleOrder.prepare root rest = some p ∧
    Modules.Links (database (root::rest)) root.name .ready ∧
    Modules.Links (database (root::rest)) p.code.leaf.request .ready ∧
    Modules.Links (database (root::rest)) p.code.parent.request .ready

theorem setup_iff : SetupFrom sys s fs p ↔ Prepared fs p := by
  simp only [SetupFrom,sources_iff,Prepared]
  constructor
  · rintro ⟨r,rs,read,a,b,c,d⟩; exact ⟨r,rs,read,a,b,c,d⟩
  · rintro ⟨r,rs,read,h⟩; exact ⟨r,rs,read,h.shape,h.initial,h.early,h.late⟩

def Compared (sys : System W Q R) (s : W) (diagnostic : Bool) (fs : List Modules.File) :=
  ∃ p first js ks t u, SetupFrom sys s fs p ∧ p.code.rejects = diagnostic ∧
    OrderJobs.Execution .es2025 p first js t ∧ OrderResults.Seen .es2025 p.code (!diagnostic) t ∧
    OrderJobs.Execution .es2026 p first ks u ∧ OrderResults.Seen .es2026 p.code true u

theorem file (sys : System W Q R) (s : W) {diagnostic} :
    Evidence diagnostic fs ↔ Compared sys s diagnostic fs := by
  constructor
  · rintro ⟨p,src,mode,⟨t,old,a⟩,u,current,b⟩
    obtain ⟨x,js,m⟩ := OrderJobs.run_iff.mpr old
    obtain ⟨y,ks,n⟩ := OrderJobs.run_iff.mpr current
    have eq := Option.some.inj ((OrderJobs.execution_iff.mp m).1.symm.trans
      (OrderJobs.execution_iff.mp n).1)
    subst y
    exact ⟨p,x,js,ks,t,u,setup_iff.mpr src,mode,m,OrderResults.seen_iff.mpr a,
      n,OrderResults.seen_iff.mpr b⟩
  · rintro ⟨p,x,js,ks,t,u,src,mode,m,a,n,b⟩
    exact ⟨p,setup_iff.mp src,mode,⟨t,OrderJobs.run_iff.mp ⟨x,js,m⟩,OrderResults.seen_iff.mp a⟩,
      u,OrderJobs.run_iff.mp ⟨x,ks,n⟩,OrderResults.seen_iff.mp b⟩

theorem contrast (h : Compared sys s true fs) :
    ∃ p first js ks t u id, SetupFrom sys s fs p ∧
      OrderJobs.Execution .es2025 p first js t ∧ OrderJobs.Execution .es2026 p first ks u ∧
      t.log = [p.code.parent.label,p.code.leaf.label] ∧ u.log = [p.code.leaf.label,p.code.parent.label] ∧
      t.log ≠ u.log ∧ t.reports = 0 ∧ u.reports = 1 ∧
      t.id .report = some id ∧ t.engine.lookup id = some (.settled (.rejected (.testError 0))) ∧
      t.engine.unhandled = [id] ∧ u.engine.unhandled = [] := by
  obtain ⟨p,first,js,ks,t,u,src,fail,m,a,n,b⟩ := h
  obtain ⟨miss,zero,id,binding,rejected,only⟩ := OrderResults.mismatch a
  obtain ⟨ok,one,idle⟩ := (OrderResults.seen_iff.mp b).success
  refine ⟨p,first,js,ks,t,u,id,src,m,n,?_,?_,fun eq => miss (eq.trans ok),zero,one,
    binding,rejected,only,idle⟩
  · rw [(OrderResults.seen_iff.mp a).log,expectedLog,completion,fail]; rfl
  · rw [(OrderResults.seen_iff.mp b).log,expectedLog,completion,fail]; rfl

end JsProof.JSCert.Registered.OrderFile
