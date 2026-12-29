import Test262ModuleComponentRun

/-!
Closed cyclic graph for dynamic entries, with both Promise.all orders.
The asserted sequence is used only for comparison, never to select a
dependency, an execution order or the time of the namespace read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleComponent
open Modules (File)
open ModuleSync (ready Checks)
open ModuleFrontier (gather Gathers)
open ModuleDeferredGraph (equalLog equalLog_iff)

def validate (p : Program) : Bool :=
  let target := p.middle.code.dep
  decide p.shape &&
  decide (Modules.link p.db p.root.name = some .ready) &&
  decide (Modules.link p.db p.root.code.first = some .ready) &&
  decide (Modules.link p.db p.root.code.second = some .ready) &&
  decide (ModuleLive.resolve p.db p.root.code.first "then" = some .absent) &&
  decide (ModuleLive.resolve p.db p.root.code.second "then" = some .absent) &&
  decide (ModuleLive.resolve p.db target p.middle.code.key = some .absent) &&
  decide (p.middle.code.key ≠ "then") &&
  decide (gather (p.inputs false) target = some [p.member.name]) &&
  decide (ready (p.inputs false) target = some false) &&
  decide (gather (p.inputs true) target = some []) &&
  decide (ready (p.inputs true) target = some true) &&
  equalLog (output p) p.root.code.expected

def check (files : List File) : Bool :=
  match Read.decode files with
  | none => false
  | some p => ModuleSourceBinding.unique files && validate p

def Absent (p : Program) (name k : String) :=
  Modules.Resolves p.db (.query [] ⟨name,k⟩) .absent

structure Verified (files : List File) (p : Program) : Prop where
  parsed : Read.Reads files p
  unique : ModuleSourceBinding.unique files = true
  topology : p.shape
  linked : Modules.Links p.db p.root.name .ready
  first : Modules.Links p.db p.root.code.first .ready
  second : Modules.Links p.db p.root.code.second .ready
  nonthenable : Absent p p.root.code.first "then" ∧ Absent p p.root.code.second "then"
  missing : Absent p p.middle.code.dep p.middle.code.key
  property : p.middle.code.key ≠ "then"
  popped : ∀ index order, explore p index order =
    some ⟨p.cycle,.asynchronous,.evaluated false⟩
  retained : Gathers (p.inputs false) [] [p.middle.code.dep] [p.member.name]
  owner : p.dependencies = some [p.starter.name]
  denied : ModuleCoordination.Blocked (p.inputs false) p.middle.code.dep
  released : Gathers (p.inputs true) [] [p.middle.code.dep] []
  allowed : Checks (p.inputs true) [] [p.middle.code.dep] true
  assertion : ∀ already lastFirst, run p already lastFirst = some (.done p.root.code.expected)

def Pass (files : List File) : Prop := ∃ p, Verified files p

theorem replay {files p} (parsed : Read.Reads files p)
    (distinct : ModuleSourceBinding.unique files = true) (ok : validate p = true) : Pass files := by
  unfold validate at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,equalLog_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g,a⟩,b⟩,c⟩,d⟩,e⟩,f⟩,k⟩,w⟩,r⟩,t⟩,v⟩,comparison⟩ := ok
  have waits := root_wait g w
  refine ⟨p,parsed,distinct,g,Modules.link_sound a,Modules.link_sound b,
    Modules.link_sound c,⟨Modules.resolve_sound d,Modules.resolve_sound e⟩,
    Modules.resolve_sound f,k,cycle_of_graph g,ModuleFrontier.walked w,waits,
    ModuleCoordination.blocked r,ModuleFrontier.walked t,ModuleSync.searched v,?_⟩
  intro early order
  rw [executed waits v k,comparison]

theorem sound {files} (ok : check files = true) : Pass files := by
  unfold check at ok
  cases read : Read.decode files with
  | none => rw [read] at ok; contradiction
  | some p =>
    simp only [read] at ok
    obtain ⟨distinct,ok⟩ := Bool.and_eq_true_iff.mp ok
    exact replay (Read.decoded read) distinct ok

theorem Verified.determined {files p} (ok : Verified files p) {x y log}
    (replay : run p x y = some (.done log)) : log = p.root.code.expected := by
  rw [ok.assertion] at replay
  cases replay
  rfl

end JsProof.Test262.ModuleComponent
