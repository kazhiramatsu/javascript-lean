import FlowProxyTrap
import FlowConstruct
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

/-- [[Call]] and [[Construct]] are fixed at allocation. Removing the
link must not change typeof, the ordering of a Reflect.construct
argument read, or which internal methods a later wrapper receives. -/
def wrapper (i : Nat) (constructible : Bool) : Closure :=
  ⟨[],[],some [],.undef,[],.proxyCall i constructible⟩

def attach (h : Heap) (p : Pair) (constructible : Bool) : Heap :=
  let next := reserve h p
  let entry := (h.nodes.length,wrapper h.nodes.length constructible)
  {next with extra := {next.extra with closures := entry :: h.extra.closures}}

def allocate (m : Module) (h : Heap) (p : Pair) : Option Heap :=
  if enabled m h p.target then
    match Construction.resolve m h p.target p.target with
    | some (.ok _) => some (attach h p true)
    | some (.error .typeError) => some (attach h p false)
    | _ => none
  else some (reserve h p)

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
    else
      match allocate m s.heap ⟨target,handler⟩ with
      | none => .blocked "invalid proxy target chain"
      | some h =>
        let i := s.heap.nodes.length
        let t := {s with heap := h}
        if rev then revocable t i else .write t (Act.pure (.object i))
  | _ => Act.stop .typeError

end JsProof.Flow.Proxy
