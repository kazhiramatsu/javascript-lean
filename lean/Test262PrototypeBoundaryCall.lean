import Test262PrototypeBoundaryRealm

/-! A missing set trap forwards to the target with the original proxy
as receiver. The legacy setter invoked there performs a distinct
[[SetPrototypeOf]] dispatch. An abrupt completion retains its heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PrototypeBoundary
open Objects
open DescriptorScripts (Store State V root)
open Prototypes (legacyKey)
abbrev Reply := Outcome State V

def write (r : Identity) (h : Store) (v : V) : Option Reply :=
  (Proxies.reflectSet (hooks r) (PrototypeChange.invokeWith (Prototypes.internalSet (hooks r)))
    h (.object r.proxy) legacyKey v).map (strictResult v)

def perform (r : Identity) (h : Store) (v : V) : Operation → Option Reply
  | .getter => getLink r h
  | .assign => write r h v
  | .object => Prototypes.Change.runWith (Prototypes.internalSet (hooks r))
      .object h (.object r.proxy) v
  | .reflect => Prototypes.Change.runWith (Prototypes.internalSet (hooks r))
      .reflect h (.object r.proxy) v

theorem inherited (r : Identity) (v : V)
    (live : (hooks r).link h r.proxy = .live r.target r.handler)
    (base : (hooks r).link h r.target = .ordinary)
    (missing : (hooks r).lookup h r.handler .write = (.normal none,t))
    (found : search t r.target legacyKey t.nodes.length =
      some (some ⟨root,PrototypeChange.legacy⟩)) :
    write r h v = some (strictResult v (Outcome.map (fun _ => true)
      (PrototypeChange.invokeWith (Prototypes.internalSet (hooks r))
        PrototypeChange.setter (.object r.proxy) [v] t))) := by
  unfold write
  rw [Proxies.forwarded_setter live base missing found];rfl

theorem proxy_receiver (r : Identity)
    (live : (hooks r).link h r.proxy = .live r.target r.handler)
    (base : (hooks r).link h r.target = .ordinary)
    (missing : (hooks r).lookup h r.handler .write = (.normal none,t))
    (found : search t r.target legacyKey t.nodes.length =
      some (some ⟨root,PrototypeChange.legacy⟩))
    (thrown : Prototypes.internalSet (hooks r) t r.proxy p = some (.throwValue err,u)) :
    write r h (Prototypes.encode p) = some (.throwValue err,u) := by
  rw [inherited r _ live base missing found]
  have invoked : PrototypeChange.invokeWith (Prototypes.internalSet (hooks r))
      PrototypeChange.setter (.object r.proxy) [Prototypes.encode p] t = (.throwValue err,u) := by
    change (Prototypes.Change.runWith (Prototypes.internalSet (hooks r)) .legacy
      t (.object r.proxy) (Prototypes.encode p)).getD (PrototypeChange.invalid t) = _
    rw [Prototypes.Change.set_error _ thrown]
    rfl
  rw [invoked];rfl

-- A distinct ordinary receiver, a proxy of a second object inheriting
-- from that receiver, and an ordinary leaf inheriting from the proxy.
def owner := 5
def subject := 8
def leaf := 9

def chain (optional : Bool) : Store :=
  let a := ((PrototypeChange.start optional).allocate DescriptorScripts.normalObject).2
  let b := (a.allocate {prototype := some owner}).2
  let c := (b.allocate DescriptorScripts.normalObject).2
  let d := (c.allocate {}).2
  (d.allocate {prototype := some subject}).2

def chainLink (i : ObjectId) : Proxies.Link :=
  if i == subject then .live 6 7 else .ordinary

def ordinary (i : ObjectId) :=
  match chainLink i with
  | .ordinary => true
  | _ => false

def shadowed (optional : Bool) :=
  PrototypeChange.assignWith (Prototypes.Boundary.update ordinary) (chain optional)
    owner owner (.object leaf)

theorem break_at_proxy (optional : Bool) :
    chainLink subject = .live 6 7 ∧
    (chain optional).node 6 = some {prototype := some owner} ∧
    Prototypes.Boundary.Follows ordinary (chain optional) owner (some leaf)
      (chain optional).nodes.length false := by
  refine ⟨rfl,rfl,?_⟩
  refine .step (o := {prototype := some subject}) (by decide) rfl rfl ?_
  exact .stop (by decide) rfl

theorem installed :
    ∃ after, shadowed true = some (.normal (.object leaf),after) ∧
      Lineage.direct after owner = some (.normal (.object leaf),after) := by
  let after := Prototypes.replace (chain true) owner DescriptorScripts.normalObject (some leaf)
  exact ⟨after,rfl,rfl⟩

end JsProof.Test262.PrototypeBoundary
