import ObjectProxyForwardRun
import ObjectProxyKeyList
import ObjectIntegrityOrdinary

/-!
§10.5.11 Proxy [[OwnPropertyKeys]]. An active trap must return an
object. CreateListFromArrayLike checks each key before the next get.
Validate the list against the heap after these reads, in trap order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Proxies.Forward
open Values

variable {S : Type}

namespace Names

structure API (S : Type) where
  links : Links S
  lookup : Lookup S
  call : Heap S → ObjectId → Value → List Value → Option (Outcome S Value)
  read : ArraySearch.Ops S
  budget : Nat

def finish (api : API S) (target : ObjectId) (v : Value) (h : Heap S) :
    Option (Outcome S (List Key)) := do
  let .object i := v | return (.typeError,h)
  let out ← KeyList.read api.read api.budget h i
  validate target out honorsKeys

def trap (api : API S) : Trapped S (List Key) := fun h f owner target =>
  if api.links h target = .ordinary then
    (api.call h f (.object owner) [.object target]).bind (fun out => out.bind (finish api target))
  else none

def run (api : API S) (fuel : Nat) :=
  through api.links api.lookup Integrity.ordinary.keys (trap api) fuel

def Listed (api : API S) (fuel : Nat) (h : Heap S) (i : ObjectId) (out : Outcome S (List Key)) :=
  Dispatched api.links api.lookup Integrity.ordinary.keys (trap api) fuel h i out

variable {api : API S} {h t u : Heap S} {i target owner f : ObjectId} {o : Object}
  {budget : Nat} {ks : List Key} {out : Outcome S (List Key)}

theorem run_iff : run api budget h i = some out ↔ Listed api budget h i out := through_iff

theorem forwards (live : api.links h i = .live target owner)
    (miss : api.lookup h owner = some (.normal none,t)) :
    run api (budget+1) h i = run api budget t target := only_target live miss

theorem invoked (live : api.links h i = .live target owner)
    (picked : api.lookup h owner = some (.normal (some f),t))
    (plain : api.links t target = .ordinary)
    (answer : api.call t f (.object owner) [.object target] = some (.normal v,u)) :
    run api (budget+1) h i = finish api target v u := by
  rw [run,only_trap live picked,trap,ite_eq_left plain,answer];rfl

theorem validated (got : KeyList.Obtained api.read api.budget h i ks t)
    (site : t.node target = some o) :
    finish api target (.object i) h = checked (honorsKeys o ks) t ks := by
  change (KeyList.read api.read api.budget h i).bind (fun out => validate target out honorsKeys) = _
  rw [KeyList.read_iff.mpr got]
  change (t.node target).bind (fun obj => checked (honorsKeys obj ks) t ks) = _
  rw [site];rfl

theorem exact_order (got : KeyList.Obtained api.read api.budget h i ks t)
    (site : t.node target = some o) (ok : honorsKeys o ks = true) :
    finish api target (.object i) h = some (.normal ks,t) := by
  rw [validated got site,ok];rfl

theorem duplicate (got : KeyList.Obtained api.read api.budget h i ks t)
    (site : t.node target = some o) (dup : ¬ks.Nodup) :
    finish api target (.object i) h = some (.typeError,t) := by
  rw [validated got site]
  have no : honorsKeys o ks = false := Bool.eq_false_iff.mpr
    (fun yes => dup ((honorsKeys_iff _ _).mp yes).1)
  rw [no];rfl

theorem missing_fixed (got : KeyList.Obtained api.read api.budget h i ks t)
    (site : t.node target = some o) {k : Key} (inObj : k ∈ o.ownKeys)
    (fixed : omittable o k = false) (missing : k ∉ ks) :
    finish api target (.object i) h = some (.typeError,t) := by
  rw [validated got site]
  have no : honorsKeys o ks = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    rcases ((honorsKeys_iff _ _).mp yes).2.1 k inObj with can | mem
    · rw [fixed] at can;cases can
    · exact missing mem
  rw [no];rfl

end Names

end JsProof.Objects.Proxies.Forward
