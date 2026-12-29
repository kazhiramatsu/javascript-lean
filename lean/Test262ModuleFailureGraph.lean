import Test262ModuleFailureSyntax
import Test262ModuleSyncReady

/-!
Static requests are traversed when linking their enclosing module.
Dynamic requests are linked at the corresponding await. Linking an
import-defer edge creates the binding without executing the target.
The forwarded value must resolve to that exact namespace, even when
the wrapper is loaded after a failed evaluation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleFailure
open ModuleDeferredGraph (Edge binding)
open ModuleSync (Inputs Checks ready)

def Origin.header : Origin → List Edge
  | .twice x _ | .early x _ => [.deferred x "ns"]
  | .late .. => []

def Origin.dynamicImport : Origin → Bool
  | .twice .. => false
  | _ => true

def Forwarder.header (f : Forwarder) : List Edge := [.deferred f.target "ns"]

def Forwarder.record (f : Forwarder) :=
  Modules.record (f.header.flatMap Edge.items ++ [.publish "ns" "ns"])

def Program.db (p : Program) : Modules.Table :=
  let root := Modules.record (p.entry.origin.header.flatMap Edge.items)
  [(p.root,.valid root),(p.owner,.valid (Modules.record []))] ++
    p.bridge.toList.map fun (x,f) => (x,.valid f.record)

def Program.before (p : Program) : Inputs :=
  ⟨p.db,fun x => if x == p.root then .evaluating else .linked false⟩

def Program.after (p : Program) : Inputs :=
  ⟨p.db,fun x => if x = p.owner then .evaluated true else p.before.phase x⟩

def demands (k : String) := ModuleDeferred.mapped (.name k) = some k

instance (k) : Decidable (demands k) := by unfold demands; infer_instance

def Program.route (p : Program) : Prop :=
  match p.entry.origin,p.bridge with
  | .twice _ k,none =>
    binding "ns" p.entry.origin.header = some p.owner ∧ demands k
  | .early _ x,none =>
    binding "ns" p.entry.origin.header = some p.owner ∧ x = p.owner
  | .late x y,some (z,f) =>
    x = p.owner ∧ y = z ∧ binding "ns" f.header = some p.owner ∧
    ModuleLive.resolve p.db z "ns" = some (.found ⟨z,"ns"⟩) ∧
    ModuleLive.resolve p.db z "then" = some .absent ∧
    Modules.link p.db z = some .ready
  | _,_ => False

instance (p : Program) : Decidable p.route := by
  unfold Program.route
  split <;> infer_instance

def Program.prepared (p : Program) : Prop :=
  Modules.link p.db p.root = some .ready ∧
  Modules.link p.db p.owner = some .ready ∧
  p.route ∧ demands p.entry.key ∧ ready p.before p.owner = some true

instance (p : Program) : Decidable p.prepared := by
  unfold Program.prepared
  infer_instance

structure Linked (p : Program) : Prop where
  root : Modules.Links p.db p.root .ready
  target : Modules.Links p.db p.owner .ready
  identity : p.route
  trigger : demands p.entry.key
  first : Checks p.before [] [p.owner] true
  second : Checks p.after [] [p.owner] true

theorem prepared {p : Program} (h : p.prepared) : Linked p :=
  ⟨Modules.link_sound h.1,Modules.link_sound h.2.1,h.2.2.1,h.2.2.2.1,
   ModuleSync.searched h.2.2.2.2,ModuleSync.settled (by simp [Program.after])⟩

theorem Linked.forward {p : Program} (h : Linked p) {x y z f}
    (entry : p.entry.origin = .late x y) (dep : p.bridge = some (z,f)) :
    x = p.owner ∧ y = z ∧ f.target = p.owner ∧ Modules.Links p.db z .ready ∧
    Modules.Resolves p.db (.query [] ⟨z,"ns"⟩) (.found ⟨z,"ns"⟩) ∧
    Modules.Resolves p.db (.query [] ⟨z,"then"⟩) .absent := by
  have r := h.identity
  unfold Program.route at r
  rw [entry,dep] at r
  obtain ⟨a,b,c,d,e,g⟩ := r
  exact ⟨a,b,Option.some.inj c,Modules.link_sound g,Modules.resolve_sound d,Modules.resolve_sound e⟩

end JsProof.Test262.ModuleFailure
