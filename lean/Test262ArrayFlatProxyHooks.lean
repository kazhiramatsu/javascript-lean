import Test262ArrayFlatProxyTrace

/-!
ECMA-262 (2025) §§10.5.7–8, 28.1.5, 28.1.8. The reflected property is
already a property key. Both proxy invariants use the post-trap target.
Unsupported internal trap work cannot satisfy a successful operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reply Reads)
open ArrayFlatSpecies.Read (arrayTerm)

def Links.readHooks (p : Links) : Proxies.Hooks State :=
  {Proxies.inert with
    link := p.link
    lookup := fun h i m =>
      if i = handler ∧ m = .read ∧ checkedField h i (key "get") (.object getTrap) = true then
        (.normal (some getTrap),h) else (.typeError,h)
    read := fun h f self target k r =>
      if f = getTrap ∧ self = handler then
        (getBody h target k r).getD (.typeError,h)
      else (.typeError,h)}

def Links.get (p : Links) (h : Memory) (i : Nat) (k : Key) :=
  Proxies.get p.readHooks IteratorCells.invoke h i k (.object i)

def chooseHas (h : Memory) (i : Nat) : Option (Outcome State (Option ObjectId)) := do
  guard (decide (i = handler))
  guard (checkedField h i (key "has") (.object hasTrap))
  return (.normal (some hasTrap),h)

def hasTrapCall (h : Memory) (f : Nat) (self : V) : List V → Option Reply
  | [.object target,v] => do
    guard (decide (f = hasTrap ∧ self = .object handler))
    hasBody h target (← fromKey v)
  | _ => none

def Links.hasHooks (p : Links) : Proxies.Presence.Hooks State :=
  ⟨p.link,chooseHas,hasTrapCall⟩

def Links.has (p : Links) (h : Memory) (i : Nat) (k : Key) :=
  Proxies.Presence.run p.hasHooks h i k

variable {p : Links} {h t : Memory} {i target : Nat} {k : Key} {v : V}

theorem get_invoked
    (live : p.link h i = .live target handler)
    (ordinary : p.link h target = .ordinary)
    (found : checkedField h handler (key "get") (.object getTrap) = true) :
    p.get h i k =
      Proxies.validate target ((getBody h target k (.object i)).getD (.typeError,h))
        (fun o x => Proxies.honorsRead x (o.own k)) := by
  have chosen : p.readHooks.lookup h handler .read = (.normal (some getTrap),h) :=
    ite_eq_left ⟨rfl,rfl,found⟩
  rw [Links.get,Proxies.get,Proxies.trapped_after_lookup
    (t:=target) (handler:=handler) live ordinary chosen]
  rfl

theorem get_ok
    (live : p.link h i = .live target handler)
    (ordinary : p.link h target = .ordinary)
    (ok : p.get h i k = some (.normal v,t)) :
    Reads h handler (key "get") (.object getTrap) ∧
    ∃ u o, Appended getLog h k u ∧ Reads u reflect (key "get") (.object reflectGet) ∧
      Get IteratorCells.invoke u target k (.object i) u.nodes.length (.normal v,t) ∧
      t.node target = some o ∧ Proxies.honorsRead v (o.own k) = true := by
  by_cases found : checkedField h handler (key "get") (.object getTrap) = true
  · rw [get_invoked live ordinary found] at ok
    cases body : getBody h target k (.object i) with
    | none => rw [body] at ok;cases ok
    | some out =>
      rw [body] at ok
      obtain ⟨result,z⟩ := out
      cases result with
      | normal x =>
        obtain ⟨o,node,test⟩ := unpack ok
        unfold Proxies.checked at test
        split at test
        next valid =>
          cases test
          obtain ⟨u,logged,method,read⟩ := get_forwarded body
          exact ⟨checked_get found,u,o,logged,method,read,node,valid⟩
        next => cases test
      | _ => cases ok
  · have missing : p.readHooks.lookup h handler .read = (.typeError,h) :=
      ite_eq_right (fun yes => found yes.2.2)
    have head : p.readHooks.link h i = .live target handler := live
    have next : p.readHooks.link h target = .ordinary := ordinary
    rw [Links.get,Proxies.get,Proxies.dispatch,head] at ok
    dsimp only at ok
    rw [next] at ok
    dsimp only at ok
    rw [missing] at ok
    cases ok

theorem has_args (h : Memory) (target : Nat) (k : Key) :
    hasTrapCall h hasTrap (.object handler) [.object target,value k] = hasBody h target k := by
  cases k <;> rfl

theorem has_rejects_extra (h : Memory) (target : Nat) (k : Key) (v : V) :
    hasTrapCall h hasTrap (.object handler) [.object target,value k,v] = none := rfl

theorem has_settled
    (live : p.link h i = .live target handler)
    (ordinary : p.link h target = .ordinary)
    (found : checkedField h handler (key "has") (.object hasTrap) = true)
    (body : hasBody h target k = some (.normal v,t)) :
    p.has h i k = Proxies.Presence.settle target k v t := by
  have chosen : p.hasHooks.method h handler = some (.normal (some hasTrap),h) := by
    change chooseHas h handler = _
    unfold chooseHas
    rw [found]
    rfl
  exact Proxies.Presence.called live ordinary chosen ((has_args h target k).trans body)

theorem has_ok {z} (ok : p.has h i k = some z) :
    Proxies.Presence.Executed p.hasHooks h i k z :=
  Proxies.Presence.run_iff.mp ok

theorem live_has {z}
    (live : p.link h i = .live target handler)
    (ok : p.has h i k = some z) :
    Reads h handler (key "has") (.object hasTrap) ∧
    ∃ u hit, Appended hasLog h k u ∧ Reads u reflect (key "has") (.object reflectHas) ∧
      Search u target k u.nodes.length hit ∧
      Proxies.Presence.Settled target k (flag hit.isSome) u z := by
  have observed := has_ok ok
  have head : p.hasHooks.link h i = .live target handler := live
  rw [Proxies.Presence.Executed,head] at observed
  obtain ⟨_,next⟩ := observed
  cases next with
  | typeError bad | thrown bad =>
    obtain ⟨_,_,bad⟩ := unpack bad
    obtain ⟨_,_,bad⟩ := unpack bad
    cases bad
  | normal bad =>
    obtain ⟨_,_,bad⟩ := unpack bad
    obtain ⟨_,found,bad⟩ := unpack bad
    cases bad
    next result =>
      change Outcome.Then (hasTrapCall h hasTrap (.object handler) [.object target,value k])
        (Proxies.Presence.Settled target k) z at result
      rw [has_args] at result
      refine ⟨checked_get (guarded found),?_⟩
      cases result with
      | typeError body | thrown body =>
        obtain ⟨_,_,_,_,_,eq⟩ := has_forwarded body
        cases eq
      | normal body settled =>
        obtain ⟨u,hit,app,method,search,eq⟩ := has_forwarded body
        cases eq
        exact ⟨_,_,app,method,search,settled⟩
end JsProof.Test262.ArrayFlatProxy
