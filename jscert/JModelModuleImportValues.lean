import JModelModuleDelivery
import JModelModuleTree
import Test262ModuleImportValues

/-!
Both top-level await and then observers examine cells of the same
finished dependency. Resolution is relational, so each key retains its
actual resolved binding. Cell reads are executed on the terminal world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImportValues
open Test262 Test262.ModuleTree Test262.ModuleImportValues Values
open Test262.ModuleImportReaction (space)
open Flow (Plan Runs System)
open ModuleTurns ModuleDelivery

variable {W Q R : Type} {sys : System (World × W) Q R}
  {s t : World} {w z : W} {src : Source} {chain : Bool}

def lookupCell (cell : Cell) : Plan (World × W) Q R Datum :=
  .read fun cur => match ModuleTree.read cur.1 cell with
    | some (.scalar d) => .done d
    | _ => .blocked "expected initialized scalar export"

theorem cell_iff {cell : Cell} {v : Datum} :
    Runs sys (lookupCell cell) (s,w) v (t,z) ↔
    ModuleTree.read s cell = some (.scalar v) ∧ s = t ∧ w = z := by
  rw [lookupCell,Runs.read_iff]
  dsimp only
  cases h : ModuleTree.read s cell with
  | none =>
    constructor
    · intro run; cases run
    · rintro ⟨bad,_⟩; cases bad
  | some value =>
    cases value with
    | scalar d =>
      constructor
      · intro run; cases run; exact ⟨rfl,rfl,rfl⟩
      · rintro ⟨same,rfl,rfl⟩; cases same; exact .done
    | object _ | testError _ | promise _ =>
      constructor
      · intro run; cases run
      · rintro ⟨bad,_⟩; cases bad

def Inspected (sys : System (World × W) Q R) (w : W) (src : Source) (s : World) :
    Checks → Prop
  | [] => True
  | x :: rest =>
    (∃ ref, Modules.Resolves (database [src]) (.query [] ⟨src.name,x.1⟩) (.found ref) ∧
      Runs sys (lookupCell ref) (s,w) x.2 (s,w)) ∧ Inspected sys w src s rest

theorem inspected_iff {xs : Checks} :
    Inspected sys w src s xs ↔ ∀ x ∈ xs, ReadsValue src s x.1 x.2 := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => trivial⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨⟨ref,found,run⟩,tail⟩ y h
      cases h with
      | head => exact ⟨ref,found,(cell_iff.mp run).1⟩
      | tail _ mem => exact ih.mp tail y mem
    · intro h
      obtain ⟨ref,found,value⟩ := h x (.head _)
      exact ⟨⟨ref,found,cell_iff.mpr ⟨value,rfl,rfl⟩⟩,
        ih.mpr (fun y mem => h y (.tail _ mem))⟩

structure Evaluated (sys : System (World × W) Q R) (w : W) (src : Source) (s : World) : Prop where
  awaits : src.hasTLA = true
  localOnly : src.requests = []
  pureBody : ∀ i ∈ src.body, ModuleImportValues.Read.pureBody i = true
  link : Modules.Links (database [src]) src.name .ready
  noThen : Modules.Resolves (database [src]) (.query [] ⟨src.name,"then"⟩) .absent
  turns : Terminal sys w (context src []) (initial [src]) s
  once : Modules.distinct s.started = true ∧ Modules.distinct s.finished = true
  active : src.name ∈ s.started ∧ src.name ∈ s.finished
  quiet : s.pending = [] ∧ s.engine.queue = [] ∧ s.engine.unhandled = []
  delivered : s.engine.lookup 0 = some (.settled ModuleAsync.normal)
  succeeds : s.failed = false ∧ s.reports = [] ∧ s.checks = []

theorem evaluated_iff : Evaluated sys w src s ↔ Finishes src s := by
  constructor
  · intro h
    exact ⟨h.awaits,h.localOnly,h.pureBody,h.link,h.noThen,terminal_iff.mp h.turns,
      h.once,h.active,h.quiet,h.delivered,h.succeeds⟩
  · intro h
    exact ⟨h.asynchronous,h.noImports,h.pure,h.linked,h.nonthenable,terminal_iff.mpr h.execution,
      h.once,h.active,h.quiet,h.delivered,h.succeeds⟩

def Observations (sys : System (World × W) Q R) (jobs : System (ModuleImportReaction.Engine × W) Q R)
    (w : W) (chain : Bool) (files : List Modules.File) : Prop :=
  ∃ f g c src s, files = [f,g] ∧
    ModuleRead.Read sys (ModuleImportValues.Read.client chain) f (initial [],w) c (initial [],w) ∧
    Loaded sys w g src ∧ ModuleSourceBinding.unique [f,g] = true ∧ c.target = src.name ∧
    Evaluated sys w src s ∧ c.fields ≠ [] ∧ Inspected sys w src s c.fields ∧
    ∀ late, Delivered jobs w space late chain

theorem file (sys : System (World × W) Q R) (jobs : System (ModuleImportReaction.Engine × W) Q R)
    (w : W) {files : List Modules.File} :
    ModuleImportValues.Pass chain files ↔ Observations sys jobs w chain files := by
  constructor
  · rintro ⟨f,g,c,src,s,order,h⟩
    exact ⟨f,g,c,src,s,order,ModuleRead.read_iff.mpr ⟨h.entry,rfl⟩,loaded_iff.mpr h.loaded,
      h.names,h.target,evaluated_iff.mpr h.driven,h.tests,inspected_iff.mpr h.values,
      fun late => delivered_iff.mpr (h.delivery late)⟩
  · rintro ⟨f,g,c,src,s,order,entry,loaded,names,target,eval,tests,values,delivery⟩
    exact ⟨f,g,c,src,s,order,(ModuleRead.read_iff.mp entry).1,loaded_iff.mp loaded,
      names,target,evaluated_iff.mp eval,tests,inspected_iff.mp values,
      fun late => delivered_iff.mp (delivery late)⟩

theorem all_runs {xs : Checks} (h : Evaluated sys w src s) (ok : Inspected sys w src s xs)
    (another : Terminal sys z (context src []) (initial [src]) t) :
    Inspected sys z src t xs := by
  cases ModuleTurns.unique h.turns another
  exact inspected_iff.mpr (inspected_iff.mp ok)

end JsProof.JSCert.Registered.ImportValues
