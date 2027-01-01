import FlowModuleLiveSlots
import FlowSeries

/-!
Instantiate every source before executing any module body. Resolve each
imported name to a target address without reading the target. This supports
cycles, including imports of bindings that have not been initialized.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleLiveComposition
open ModuleLive (Location Slot Env V slot put UnitSource Graph Cmd)
open Flow.Linear (effect fetch insist machine expansion)
open Flow (Runs)

def introduce (db : Modules.Table) (owner : String) : Cmd → Code Unit
  | .declaration x d =>
    let key := Modules.Binding.mk owner x
    store key (ModuleLive.initial key d)
  | .request r (.namespaceObject x) =>
    store ⟨owner,x⟩ (.direct false (some (.space r.name)))
  | .request r (.named key x) =>
    .read fun _ => fetch (ModuleLive.resolve db r.name key) fun
      | .found target => store ⟨owner,x⟩ (.indirect target)
      | _ => .blocked "unresolved named import"
  | _ => .done ()

def declarations (db : Modules.Table) (src : UnitSource) :=
  (store ⟨src.name,ModuleLive.namespaceKey⟩ (.direct false (some (.space src.name)))).bind
    fun _ => Flow.Series.compile (introduce db src.name) src.code

def instantiate (db : Modules.Table) := Flow.Series.compile (declarations db)

def Created (db : Modules.Table) (s : Env) (g : Graph) (t : Env) : Prop :=
  Flow.VM.Trace expansion (Flow.VM.start (instantiate db g) s) (Flow.VM.start (.done ()) t)

variable {db : Modules.Table} {owner : String} {s t : Env} {g h : Graph} {src : UnitSource}

theorem introduce_eq (db : Modules.Table) (owner : String) (s : Env) (cmd : Cmd) :
    effect (introduce db owner cmd) s = (ModuleLive.introduce db owner s cmd).map (Prod.mk ()) := by
  cases cmd with
  | request r kind =>
    cases kind with
    | named key x =>
      rw [introduce,effect,ModuleLive.introduce]
      rcases ModuleLive.resolve db r.name key with _|(_|_|_) <;> rfl
    | _ => rfl
  | _ => rfl

theorem introduce_iff {c : Cmd} :
    Runs machine (introduce db owner c) s () t ↔ ModuleLive.introduce db owner s c = some t := by
  rw [Flow.Linear.runs_iff,introduce_eq]
  cases ModuleLive.introduce db owner s c with
  | none => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩
  | some u => constructor <;> intro h <;> cases h <;> rfl

def prepare (db : Modules.Table) (s : Env) (src : UnitSource) :=
  src.code.foldlM (ModuleLive.introduce db src.name)
    (put s ⟨src.name,ModuleLive.namespaceKey⟩ (.direct false (some (.space src.name))))

theorem declarations_iff : Runs machine (declarations db src) s () t ↔
    prepare db s src = some t := by
  rw [declarations,store,Flow.Plan.bind,Runs.read_iff,
    Flow.Plan.bind,Runs.write_iff,Flow.Plan.bind]
  exact Flow.Series.execute (run := ModuleLive.introduce db src.name) introduce_iff

theorem created_iff : Created db s g t ↔ g.foldlM (prepare db) s = some t :=
  Flow.VM.execution_iff.trans (Flow.Series.execute declarations_iff)

theorem instantiate_iff : Created db [] g t ↔ ModuleLive.instantiate db g = some t :=
  created_iff

theorem created_append : Created db s (g ++ h) t ↔
    ∃ u, Created db s g u ∧ Created db u h t := Flow.Series.trace_append

theorem Created.unique {u : Env} (a : Created db s g t) (b : Created db s g u) : t = u :=
  Option.some.inj ((created_iff.mp a).symm.trans (created_iff.mp b))

end JsProof.Test262.ModuleLiveComposition
