import Test262FunctionProxyThrowCapture

/-! Proxy [[Get]] captures the target before calling the handler.
The trap calls handle.revoke(), then returns normally. Validation
consults the captured target whose prototype property is writable. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.FunctionProxyThrow
open Objects Proxies
open ErrorRealm (Origin Fault Catch caught_iff wrong_realm)
open Proxies.Forward.Revocation (Store State created release revoke links cleared)
open ProxyForward (innerId handlerId targetId trapId otherId resultId objectProto functionProto)
open GeneratorMeta (key fn hidden str)
open ConstructorRealm (protoKey)

inductive Reply where
  | implicit
  | null
  | handle
  deriving Lean.ToExpr

def Reply.value : Reply → Objects.Value
  | .implicit => .undef
  | .null => .primitive .null
  | .handle => .object resultId

def lookup (h : Store) (owner : ObjectId) (methodName : Proxies.Method) :=
  match methodName with
  | .read => (ProxyForward.lookup "get" h owner).getD (.typeError,h)
  | _ => (.typeError,h)

def invoke (reply : Reply) (h : Store) : Outcome State Objects.Value :=
  match Objects.get ProxyForward.inert h resultId (key "revoke") (.object resultId) 1 with
  | some (.normal (.object f),t) =>
    if f = otherId then
      match revoke t with
      | (.normal _,u) => (.normal reply.value,u)
      | (_,u) => (.typeError,u)
    else (.typeError,t)
  | _ => (.typeError,h)

def hooks (reply : Reply) : Hooks State :=
  {Proxies.inert with
    link := forwarding
    lookup := lookup
    read := fun h f owner t k recv =>
      if f = trapId ∧ owner = handlerId ∧ t = targetId ∧ k = protoKey ∧
        recv = .object innerId then invoke reply h else (.typeError,h)}

theorem called (r : Origin) (reply : Reply) :
    (hooks reply).read (fresh r) trapId handlerId targetId protoKey (.object innerId) =
      (.normal reply.value,revoked r) := rfl

def access (reply : Reply) (h : Store) (i : ObjectId) :=
  Proxies.get (hooks reply) ProxyForward.inert h i protoKey (.object i)

theorem writable (v : Objects.Value) :
    target.own protoKey = some (.data (.object 13) true false false) ∧
    honorsRead v (target.own protoKey) = true := ⟨rfl,rfl⟩

theorem read_prototype (r : Origin) (reply : Reply) :
    access reply (fresh r) innerId = some (.normal reply.value,revoked r) := by
  have result := Proxies.read_normal
    (hooks:=hooks reply) (i:=innerId) (h:=fresh r) (t:=targetId)
    (handler:=handlerId) (f:=trapId) (h':=fresh r) (o:=target)
    rfl rfl rfl (called r reply) rfl ProxyForward.inert
  rw [(writable reply.value).2] at result
  exact result

theorem no_second_read (r : Origin) (reply : Reply) :
    access reply (revoked r) innerId = some (.typeError,revoked r) := rfl

end JsProof.Test262.FunctionProxyThrow
