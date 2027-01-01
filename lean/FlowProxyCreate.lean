import FlowProxyTrap
import FlowCapture
import ObjectProxyRevocation

/-! Construction and revocation. A proxy has its own object identity and
private elements. Its ordinary-looking node reserves the address. Public
methods must use the proxy link before examining descriptors. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy

def release (i : Nat) : List (Nat × Option Pair) → List (Nat × Option Pair)
  | [] => []
  | (j,data) :: rest =>
    if i = j then (j,none) :: rest else (j,data) :: release i rest

def clear (h : Heap) (i : Nat) : Heap :=
  {h with extra := {h.extra with proxies := release i h.extra.proxies}}

def revoke (i : Nat) : Action Val :=
  .read fun s =>
    match link s.heap i with
    | .ordinary => .blocked "missing revocable proxy"
    | .revoked => Act.pure .undef
    | .live _ => .write {s with heap := clear s.heap i} (Act.pure .undef)

def reserve (h : Heap) (p : Pair) : Heap :=
  let next := (h.allocate {}).2
  {next with extra := {h.extra with proxies := (h.nodes.length,some p) :: h.extra.proxies}}

def addRevoker (h : Heap) (i : Nat) : Heap :=
  let fn : Closure := ⟨[],[],some [],.undef,[],.revoker i⟩
  let next := (h.allocate (Closure.surface [] (some []))).2
  {next with extra := {h.extra with closures := (h.nodes.length,fn) :: h.extra.closures}}

def revocable (s : World) (i : Nat) : Action Val :=
  let revokeId := s.heap.nodes.length
  let next := addRevoker s.heap i
  let result : Objects.Object :=
    {prototype := some 0,properties :=
      [(key "proxy",.fresh (.object i)),(key "revoke",.fresh (.object revokeId))]}
  let (id,h) := next.allocate result
  .write {s with heap := h} (Act.pure (.object id))

def create (m : Module) (rev : Bool) : List Val → Action Val
  | .object target :: .object handler :: _ => .read fun s =>
    if (s.heap.node target).isNone || (s.heap.node handler).isNone then
      .blocked "invalid proxy input"
    else if enabled m s.heap target then .blocked "callable proxy target"
    else
      let i := s.heap.nodes.length
      let t := {s with heap := reserve s.heap ⟨target,handler⟩}
      if rev then revocable t i else .write t (Act.pure (.object i))
  | _ => Act.stop .typeError

end JsProof.Flow.Proxy
