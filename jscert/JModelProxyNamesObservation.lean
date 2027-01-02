import JModelProxyNamesCompare
import JModelProxyNamesCollect

/-! Own-key order is observed on the trap result before any client
filter. Only Object.keys performs the string descriptor walk. -/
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
variable {h u t : Heap Memory} {k : Key} {ks xs ys : List Key}
  {i j : ObjectId} {p : Script}

def observe (p : Script) (ks : List Key) : Command Memory :=
  match p.observation with
  | .reflect expected => compare ks expected false
  | .enumerable expected => (collect p.exposed ks).bind fun actual =>
    compare actual expected false
  | .names a b n => names ks a b n
  | .result => match p.model with
    | .active expected => compare ks expected true
    | _ => .blocked "no returned key array"

theorem observed :
    (∃ t, Runs machine (observe p ks) h () t) ↔ Test262.ProxyNames.Seen p ks h := by
  unfold observe Test262.ProxyNames.Seen
  cases op : p.observation with
  | enumerable expected =>
    constructor
    · rintro ⟨t,run⟩
      obtain ⟨actual,u,picked,rest⟩ := Runs.bind_iff.mp run
      exact ⟨actual,u,collected.mp picked,compared.mp ⟨_,rest⟩⟩
    · rintro ⟨actual,u,picked,ok⟩
      obtain ⟨t,run⟩ := compared.mpr ok
      exact ⟨t,Runs.bind_iff.mpr ⟨_,_,collected.mpr picked,run⟩⟩
  | reflect =>
    dsimp only
    rw [Test262.ProxyNames.check,op]
    exact compared
  | names =>
    dsimp only
    rw [Test262.ProxyNames.check,op]
    exact by_name
  | result =>
    dsimp only
    rw [Test262.ProxyNames.check,op]
    dsimp only
    cases p.model with
    | active => exact compared
    | _ => exact ⟨fun ⟨t,no⟩ => (by cases no),fun no => (by cases no)⟩

def execute (p : Script) : Command Memory :=
  (setup p).bind fun _ =>
    (ProxyTransit.successes (run (api p.model) (named "ownKeys") 3 p.exposed)).bind (observe p)

theorem execution :
    Runs machine (execute p) (initialHeap p) () t ↔
      ∃ h ks u, Runs machine (setup p) (initialHeap p) () h ∧ Selected p h ks u ∧
        Runs machine (observe p ks) u () t := by
  rw [execute,Runs.bind_iff]
  constructor
  · rintro ⟨_,h,first,rest⟩
    obtain ⟨ks,u,hit,last⟩ := Runs.bind_iff.mp rest
    exact ⟨h,ks,u,first,(ProxyCommit.endpoint (lookup:=(api p.model).lookup)
      (ProxyTransit.names "ownKeys")).mpr (ProxyTransit.succeeded.mp hit),last⟩
  · rintro ⟨h,ks,u,first,seen,last⟩
    exact ⟨(),_,first,Runs.bind_iff.mpr ⟨ks,u,ProxyTransit.succeeded.mpr
      ((ProxyCommit.endpoint (lookup:=(api p.model).lookup)
        (ProxyTransit.names "ownKeys")).mp seen),last⟩⟩

end JsProof.JSCert.Registered.ProxyListing
