import Test262ModuleNamespaceInternal
import Test262ModuleSourceExport
import Test262ModuleTreeWorld
import ObjectRules
import ObjectAssignPlan

/-!
Reflect.preventExtensions through a finite chain of fresh, live
proxies around a module namespace. A missing trap forwards to the
next target with the heap returned by GetMethod. A present callable,
an abrupt lookup, or an unsupported object graph has no successful
derivation here. No lookup on the namespace itself is required.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
namespace JsProof.Test262.ModuleObject
open Objects
open GeneratorMeta (ascii key)

namespace Forward

inductive Trapless : Objects.Value → Prop where
  | undefined : Trapless .undef
  | null : Trapless (.primitive .null)

def trap := key "preventExtensions"

def missing : Objects.Value → Bool
  | .primitive .undef | .primitive .null => true
  | _ => false

theorem trapless {v} (ok : missing v = true) : Trapless v := by
  cases v with
  | primitive d => cases d <;> first | contradiction | constructor
  | _ => contradiction

variable {S : Type}

def walk (call : Calls S) (owner : String) : List ObjectId → Heap S → Option (Bool × Heap S)
  | [],h => some (ModuleNamespace.preventExtensions owner,h)
  | i::is,h => do
    let (.normal v,t) ← get call h i trap (.object i) h.nodes.length | none
    guard (missing v)
    walk call owner is t

inductive Delegates (call : Calls S) (owner : String) :
    List ObjectId → Heap S → Bool × Heap S → Prop where
  | target : Delegates call owner [] h (ModuleNamespace.preventExtensions owner,h)
  | proxy : Get call h i trap (.object i) h.nodes.length (.normal v,t) →
      Trapless v → Delegates call owner is t answer →
      Delegates call owner (i::is) h answer

theorem sound {call : Calls S} {owner ids h answer}
    (ok : walk call owner ids h = some answer) : Delegates call owner ids h answer := by
  induction ids generalizing h with
  | nil => rw [walk] at ok; cases ok; exact .target
  | cons i ids ih =>
    rw [walk] at ok
    obtain ⟨⟨r,t⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | normal v =>
      change (guard (missing v) >>= fun _ => walk call owner ids t) = some answer at rest
      cases flag : missing v with
      | false => rw [flag] at rest; contradiction
      | true =>
        rw [flag] at rest
        exact .proxy (get_iff.mpr read) (trapless flag) (ih rest)
    | _ => contradiction

theorem Delegates.result {call : Calls S} {owner ids h result}
    (trace : Delegates call owner ids h result) :
    result.1 = true ∧ ModuleNamespace.extensible owner = false := by
  induction trace with
  | target => exact ⟨rfl,rfl⟩
  | proxy _ _ _ ih => exact ih

theorem Delegates.run {call : Calls S} {owner ids h result}
    (trace : Delegates call owner ids h result) : walk call owner ids h = some result := by
  induction trace with
  | target => rfl
  | proxy found none_ _ ih =>
    rw [walk,get_iff.mp found]
    cases none_ <;> exact ih

theorem Delegates.unique {call : Calls S} {owner ids h a b}
    (p : Delegates call owner ids h a) (q : Delegates call owner ids h b) : a = b :=
  Option.some.inj (p.run.symm.trans q.run)

-- Two handler literals and their shared, ordinary Object.prototype.
def handlers : Heap Unit :=
  {nodes := [{prototype := some 2, properties := [(trap,.data .undef true true true)]},
    {prototype := some 2},{}], extra := ()}

def inert : Calls Unit := fun _ _ _ h => (.typeError,h)

theorem outer : Get inert handlers 0 trap (.object 0) 3 (.normal .undef,handlers) :=
  get_iff.mpr rfl

theorem inner : Get inert handlers 1 trap (.object 1) 3 (.normal .undef,handlers) :=
  get_iff.mpr rfl

theorem distinct :
    (handlers.node 0).bind (·.own trap) = some (.data .undef true true true) ∧
    (handlers.node 1).bind (·.own trap) = none := ⟨rfl,rfl⟩

theorem forwards (name : String) :
    Delegates inert name [0,1] handlers (true,handlers) :=
  .proxy outer .undefined (.proxy inner .undefined .target)

def client (name : String) : ModuleTree.Source :=
  ⟨name,[.request {name} (.namespaceObject "ns")],[]⟩

def graph (name : String) : ModuleLive.Graph := [⟨name,(client name).requests⟩]
def db (name : String) : Modules.Table := ModuleLive.database (graph name)

-- A namespace import creates an immutable local slot containing the
-- module's namespace. Named imports instead create indirect bindings.
def env (name : String) : ModuleLive.Env :=
  let slot := ModuleLive.Slot.direct false (some (.space name))
  ModuleLive.put (ModuleLive.put [] ⟨name,ModuleLive.namespaceKey⟩ slot) ⟨name,"ns"⟩ slot

theorem instantiated (name : String) :
    ModuleLive.instantiate (db name) (graph name) = some (env name) := rfl

theorem stored (name : String) :
    ModuleLive.get (env name) ⟨name,"ns"⟩ = some (.value (.space name)) := by
  unfold ModuleLive.get env
  rw [ModuleLive.here]
  change ModuleLive.localRead _ _ = _
  rw [ModuleLive.localRead,ModuleLive.here]
  rfl

def ready (name : String) :=
  decide (Modules.link (db name) name = some .ready) &&
    decide ((client name).locate (db name) "ns" = some ⟨name,"ns"⟩)

structure Verified (name : String) : Prop where
  graph : Modules.Links (db name) name .ready
  resolution : (client name).locate (db name) "ns" = some ⟨name,"ns"⟩
  initialized : ModuleLive.instantiate (db name) (Forward.graph name) = some (env name)
  target : ModuleLive.get (env name) ⟨name,"ns"⟩ = some (.value (.space name))
  chain : Delegates inert name [0,1] handlers (true,handlers)

theorem verified {name} (ok : ready name = true) : Verified name := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨Modules.link_sound ok.1,ok.2,instantiated name,stored name,forwards name⟩

end Forward
end JsProof.Test262.ModuleObject
