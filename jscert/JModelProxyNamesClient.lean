import JModelProxyNamesOrder
import JModelProxyUpdateSelect
import JModelProxyPlain
import JModelProxyStationary
import Test262ProxyNamesCheck

/-! The wrapper case creates an ordinary private symbol property
before resolving ownKeys. Readback uses a forwarding-only operation
that is proved to preserve memory, including on a miss. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyListing
open Objects (Heap ObjectId Key Outcome Descriptor)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies (honorsKeys)
open Objects.Proxies.Presence (keyValue)
open Objects.Proxies.Forward.Names (API)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code named)
open ProxyCommit (Stage stage EndpointAt)
open Test262.ProxyNames (Model Observation realm asArray api strings)
open Test262.ProxyForward (targetId handlerId trapId resultId inert links readThrough)
open Test262.ProxyUpdate (Memory)
open Test262.GeneratorMeta (num)
open ProxyCommit (Command expect)
abbrev Script := Test262.ProxyNames.Program
variable {h u t : Heap Memory} {k : Key} {ks xs ys : List Key}
  {i j : ObjectId} {p : Script}
open Test262.ProxyQuery (privateKey extras)
open Test262.ProxyForward (plain initial)
open ProxyTransit (readPlain)

def initialHeap (p : Script) : Heap Memory :=
  initial {} p.model.object p.inner p.outer plain plain p.model.result extras

def setup (p : Script) : Command Memory :=
  match p.model with
  | .wrapper _ v => .read fun h => expect
    (Flow.OrdinaryAccess.set (ProxyTransit.call inert) targetId privateKey v
      (.object targetId) h.nodes.length) (fun b => decide (b = true))
  | _ => .done ()

theorem setup_iff :
    Runs machine (setup p) (initialHeap p) () h ↔ realm p = some h := by
  unfold setup realm
  dsimp only
  cases eq : p.model with
  | wrapper str v =>
    rw [Runs.read_iff,ProxyCommit.bool,Flow.OrdinaryAccess.set_iff (ProxyTransit.called inert)]
    unfold initialHeap
    rw [eq]
    dsimp only
    generalize initial ({} : Memory) (Model.wrapper str v).object p.inner p.outer
      plain plain (Model.wrapper str v).result extras = start
    cases Objects.set inert start targetId privateKey v (.object targetId) start.nodes.length with
    | none => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
    | some pair =>
      obtain ⟨answer,u⟩ := pair
      cases answer with
      | normal b => cases b <;> exact ⟨fun a => (by cases a <;> rfl),fun a => (by cases a <;> rfl)⟩
      | _ => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | _ => rw [Runs.done_iff,initialHeap,eq]; exact ⟨fun a => congrArg some a.2,
      fun a => ⟨rfl,Option.some.inj a⟩⟩

def Selected (p : Script) (h : Heap Memory) (ks : List Key) (t : Heap Memory) :=
  EndpointAt links (api p.model).lookup (named "ownKeys") direct (trap (api p.model))
    3 p.exposed h ks t

theorem selected :
    Selected p h ks t ↔ Objects.Proxies.Forward.Names.Listed (api p.model) 3 h p.exposed (.normal ks,t) :=
  listed (api:=api p.model) (m:=named "ownKeys") (ProxyTransit.names "ownKeys")

theorem passive {i : ObjectId} {v} :
    Runs machine (readPlain k (.object i) inert i) h (.normal v) t → t = h := by
  apply ProxyTransit.through_fixed (ProxyTransit.named_fixed _)
    (ProxyTransit.get_fixed (fun _ _ _ _ => rfl) k _)
  intro f owner target before a after run
  cases run

end JsProof.JSCert.Registered.ProxyListing
