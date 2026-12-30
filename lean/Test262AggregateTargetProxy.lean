import Test262AggregateFieldsCopy
import ObjectProxyDispatch
import Test262FunctionOriginChain

/-!
GetPrototypeFromConstructor with a live one-layer proxy to a pristine ordinary constructor. The method receives the handler and full trap arguments. A writable, nonconfigurable target prototype permits every trap value. Only the fallback branch consults GetFunctionRealm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateTarget
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text noGetters)
open ErrorCause (hidden causeKey errorsKey Extension)
open ErrorIdentity (Target prototypeKey place seed Ready)
open AggregateFields (Store V p ctor empty)

def getKey := varKey "get"

def targetObject (proto : ObjectId) : Object := {
  prototype := some Target.here.functionRoot
  properties := [(prototypeKey,.data (.object proto) true false false)]
}

def handlerObject (fn : ObjectId) := ErrorCause.plain.put getKey (.fresh (.object fn))

structure Sites where
  target : ObjectId
  handler : ObjectId
  method : ObjectId
  proxy : ObjectId

def Sites.hooks (s : Sites) (v : V) : Proxies.Hooks (List ObjectId) :=
  { Proxies.inert with
    link _ i := if i = s.proxy then .live s.target s.handler else .ordinary
    lookup h owner method :=
      if method = .read then
        match (h.node owner).bind (fun o => o.own getKey) with
        | some (.data (.object f) _ _ _) =>
          if f = s.method then (.normal (some f),h) else (.typeError,h)
        | _ => (.typeError,h)
      else (.typeError,h)
    read h f owner base k receiver :=
      if f = s.method ∧ owner = s.handler ∧ base = s.target ∧ k = prototypeKey ∧
          receiver = .object s.proxy then (.normal v,h)
      else (.typeError,h) }

structure Installed (h : Store) (s : Sites) (proto : ObjectId) : Prop where
  target : h.node s.target = some (targetObject proto)
  handler : h.node s.handler = some (handlerObject s.method)
  separate : s.target ≠ s.proxy

structure Read (h : Store) (s : Sites) (v : V) : Prop where
  linked : (s.hooks v).link h s.proxy = .live s.target s.handler
  readGet : Get noGetters h s.handler getKey (.object s.handler) 1 (.normal (.object s.method),h)
  property : (s.hooks v).lookup h s.handler .read = (.normal (some s.method),h)
  trap : (s.hooks v).read h s.method s.handler s.target prototypeKey (.object s.proxy) = (.normal v,h)
  result : Proxies.get (s.hooks v) noGetters h s.proxy prototypeKey (.object s.proxy) = some (.normal v,h)

theorem read {h : Store} {s : Sites} (ok : Installed h s q) (v : V) : Read h s v := by
  have links : (s.hooks v).link h s.proxy = .live s.target s.handler := ite_eq_left rfl
  have ordinary : (s.hooks v).link h s.target = .ordinary := ite_eq_right ok.separate
  have getter : Get noGetters h s.handler getKey (.object s.handler) 1 (.normal (.object s.method),h) :=
    ⟨_,.own ok.handler (Object.own_put _ _ _),.data⟩
  have chosen : (s.hooks v).lookup h s.handler .read = (.normal (some s.method),h) := by
    unfold Sites.hooks
    dsimp only
    rw [ok.handler,ite_eq_left rfl]
    change (if s.method = s.method then _ else _) = _
    rw [ite_eq_left rfl]
  have trap : (s.hooks v).read h s.method s.handler s.target prototypeKey (.object s.proxy) =
      (.normal v,h) := ite_eq_left ⟨rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨links,getter,chosen,trap,?_⟩
  rw [Proxies.read_normal links ordinary chosen trap ok.target]
  rfl

def chain : FunctionOrigin.Chain := .proxy 0 (.root "NewTarget" 0)
def choose (v : V) := match v with
  | .object i => i
  | _ => (if chain.realm = 0 then Target.here else Target.other).proto .aggregate

inductive Chosen : V → ObjectId → Prop where
  | supplied : Chosen (.object i) i
  | fallback : (∀ i, v ≠ .object i) → FunctionOrigin.RealmOf chain 0 → Chosen v p

theorem choose_iff : choose v = i ↔ Chosen v i := by
  constructor
  · intro eq
    subst i
    cases v with
    | object => exact .supplied
    | _ => exact .fallback (by intro _ eq; cases eq) (FunctionOrigin.realm_iff.mp rfl)
  · intro ok
    cases ok with
    | supplied => rfl
    | fallback bad _ =>
      cases v with
      | object => exact False.elim (bad _ rfl)
      | _ => rfl

theorem unique (a : Chosen v i) (b : Chosen v j) : i = j :=
  (choose_iff.mpr a).symm.trans (choose_iff.mpr b)

end JsProof.Test262.AggregateTarget
