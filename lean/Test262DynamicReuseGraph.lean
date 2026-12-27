import Test262DynamicArgumentLoad

/-!
One closed passive dependency with no then export. A Script dynamically loads it once. For a Module, first execute the static namespace declaration and its dependency through the shared live-binding machine. Retain the environment for later imports. A self re-export must leave the execution order unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicReuse
open Modules (File)
open Objects.Assign (bind_some_iff)
open ModuleLive

inductive Goal where
  | script
  | imported (binding : String)
  deriving Repr

def Goal.entry (root dep : String) : Goal → String
  | .script => dep
  | .imported _ => root

def header (root dep x : String) : UnitSource :=
  ⟨root,[.request {name := dep} (.namespaceObject x)]⟩

def Goal.graph (root : String) (unit : UnitSource) : Goal → Graph
  | .script => [unit]
  | .imported x => [header root unit.name x,unit]

def Goal.order (root dep : String) : Goal → List String
  | .script => [dep]
  | .imported _ => [dep,root]

def Goal.location (root dep : String) : Goal → ModuleLive.Location
  | .script => ⟨dep,namespaceKey⟩
  | .imported x => ⟨root,x⟩

structure Cache where
  source : UnitSource
  slots : Env
  deriving Repr

def load (g : Goal) (root : String) (file : File) : Option Cache := do
  guard ((DynamicArgument.host root file).valid file.name)
  let unit ← Parse.one file
  guard (decide (unit.name = file.name) && unit.code.all (DynamicArgument.passive file.name))
  let graph := g.graph root unit
  let entry := g.entry root file.name
  let db := database graph
  let .ready ← Modules.link db entry | none
  let init ← instantiate db graph
  let sorted ← plan graph entry
  guard (decide (sorted.map UnitSource.name = g.order root file.name))
  let slots ← run db init sorted
  guard (decide (ModuleLive.lookup db file.name "then" = some .absent))
  guard (decide (get slots ⟨file.name,namespaceKey⟩ = some (.value (.space file.name))))
  guard (decide (get slots (g.location root file.name) = some (.value (.space file.name))))
  return ⟨unit,slots⟩

structure Loaded (g : Goal) (root : String) (file : File) (m : Cache) : Prop where
  valid : (DynamicArgument.host root file).valid file.name = true
  raw : Parse.one file = some m.source
  name : m.source.name = file.name
  closed : m.source.code.all (DynamicArgument.passive file.name) = true
  linked : Modules.Links (database (g.graph root m.source)) (g.entry root file.name) .ready
  executed : ∃ init sorted,
    instantiate (database (g.graph root m.source)) (g.graph root m.source) = some init ∧
    Orders (g.graph root m.source) [] [.visit (g.entry root file.name)] sorted ∧
    exactOrder (g.graph root m.source) sorted = true ∧
    sorted.map UnitSource.name = g.order root file.name ∧
    Runs (database (g.graph root m.source)) init sorted m.slots
  clear : ModuleLive.lookup (database (g.graph root m.source)) file.name "then" = some .absent
  dynamic : get m.slots ⟨file.name,namespaceKey⟩ = some (.value (.space file.name))
  binding : get m.slots (g.location root file.name) = some (.value (.space file.name))

theorem loaded {g root file m} (ok : load g root file = some m) : Loaded g root file m := by
  unfold load at ok
  obtain ⟨_,valid,ok⟩ := bind_some_iff.mp ok
  obtain ⟨unit,raw,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,permitted,ok⟩ := bind_some_iff.mp ok
  obtain ⟨link,linked,ok⟩ := bind_some_iff.mp ok
  cases link with
  | missing | invalid | ambiguous => cases ok
  | ready =>
    obtain ⟨init,initial,ok⟩ := bind_some_iff.mp ok
    obtain ⟨sorted,order_,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,names,ok⟩ := bind_some_iff.mp ok
    obtain ⟨slots,ran,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,clear,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,dynamic,ok⟩ := bind_some_iff.mp ok
    obtain ⟨_,binding,ok⟩ := bind_some_iff.mp ok
    cases ok
    have allowed := DynamicArgument.guard_ok permitted
    rw [Bool.and_eq_true] at allowed
    exact ⟨DynamicArgument.guard_ok valid,raw,of_decide_eq_true allowed.1,allowed.2,
      Modules.link_sound linked,⟨init,sorted,initial,(plan_ok order_).1,(plan_ok order_).2,
        of_decide_eq_true (DynamicArgument.guard_ok names),runs ran⟩,
      of_decide_eq_true (DynamicArgument.guard_ok clear),
      of_decide_eq_true (DynamicArgument.guard_ok dynamic),
      of_decide_eq_true (DynamicArgument.guard_ok binding)⟩

theorem Loaded.same {x root} {file : File} {m} (h : Loaded (.imported x) root file m) :
    get m.slots ⟨root,x⟩ = get m.slots ⟨file.name,namespaceKey⟩ :=
  h.binding.trans h.dynamic.symm

end JsProof.Test262.DynamicReuse
