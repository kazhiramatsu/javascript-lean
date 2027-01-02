import JModelModuleLogic
import JModelModuleUnit
import JModelModuleGoalRead
import Test262DynamicReuse

/-!
Connect both caller grammars to their original source bytes. The
module header must bind the actual namespace request consumed by the
body parser. The dependency uses the exact single-source parser.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ReuseRead

attribute [local congr] ModuleLogic.witness
open Test262 Test262.DynamicReuse
open Flow (Runs System)
open Flow.Linear (machine)
open ModuleLiveComposition (Created Trace instantiate_iff trace_iff)
variable {W Q R : Type} {sys : System W Q R} {s : W}
  {f : Modules.File} {strict : Bool} {r : Read.Reader} {p : Paths}
  {x path root : String} {m : Cache} {g : Goal}

theorem script_iff :
    Runs sys (GoalRead.readAs (Runtime.tokenize strict) r f.source) s p s ↔
      Read.ScriptBody r strict f.source p := by
  rw [GoalRead.script_iff]
  exact ⟨fun h => ⟨h⟩,fun h => h.statement⟩

theorem module_iff : ModuleRead.Read sys (Read.imported path) f s (x,p) s ↔
    Read.ModuleBody f.source path x p := by
  rw [ModuleRead.read_iff,and_iff_left rfl]
  constructor
  · rintro ⟨ts,scanned,parsed⟩
    obtain ⟨⟨y,t⟩,head,more⟩ := Objects.Assign.bind_some_iff.mp parsed
    obtain ⟨q,run,eq⟩ := Objects.Assign.bind_some_iff.mp more
    cases eq
    exact ⟨ts,t,scanned,head,run⟩
  · rintro ⟨ts,t,scanned,head,run⟩
    exact ⟨ts,scanned,Objects.Assign.bind_some_iff.mpr
      ⟨_,head,Objects.Assign.bind_some_iff.mpr ⟨_,run,rfl⟩⟩⟩

def Cached (sys : System W Q R) (s : W) (g : Goal) (root : String) (f : Modules.File)
    (m : Cache) :=
  let graph := g.graph root m.source
  let db := ModuleLive.database graph
  let start := g.entry root f.name
  (DynamicArgument.host root f).valid f.name = true ∧ Runs sys (ModuleUnit.source f) s m.source s ∧
    m.source.name = f.name ∧ m.source.code.all (DynamicArgument.passive f.name) = true ∧
    Modules.Links db start .ready ∧
    (∃ init sorted, Created db [] graph init ∧ ModuleLive.Orders graph [] [.visit start] sorted ∧
      ModuleLive.exactOrder graph sorted = true ∧
      sorted.map ModuleLive.UnitSource.name = g.order root f.name ∧ Trace db init sorted m.slots) ∧
    ModuleLive.lookup db f.name "then" = some .absent ∧
    Runs machine (ModuleLiveComposition.read ⟨f.name,ModuleLive.namespaceKey⟩)
      m.slots (.value (.space f.name)) m.slots ∧
    Runs machine (ModuleLiveComposition.read (g.location root f.name))
      m.slots (.value (.space f.name)) m.slots

theorem cached_iff : Cached sys s g root f m ↔ Loaded g root f m := by
  simp only [Cached,ModuleUnit.source_iff,instantiate_iff,trace_iff,ModuleLiveComposition.read_iff,
    and_true]
  constructor
  · rintro ⟨a,b,c,d,e,h,i,j,k⟩; exact ⟨a,b,c,d,e,h,i,j,k⟩
  · intro h
    exact ⟨h.valid,h.raw,h.name,h.closed,h.linked,h.executed,h.clear,h.dynamic,h.binding⟩

end JsProof.JSCert.Registered.ReuseRead
