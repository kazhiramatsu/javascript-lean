import FlowClassSearchBind
import FlowClassLinearScope
import FlowClassLinearFallback
import FlowClassSpeciesCreate
import Test262Species

/-! Proxy targets are resolved at each operation. Cached capabilities
    do not authorize dispatch on a revoked reference. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesScripts.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

abbrev Code := Flow.Linear.Code Realm
abbrev ResultCode := Flow.ObjectEffect.Code State Empty Empty

def target (i : ObjectId) : Nat → Code (Option ObjectId)
  | 0 => .blocked "proxy depth"
  | n+1 => .read fun h =>
    match entry i h.extra.proxies with
    | none => .done (some i)
    | some none => .done none
    | some (some next) => target next n

theorem target_effect (i n h) : Reads h (target i n) (SpeciesScripts.target h i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    unfold Reads
    rw [target,effect,SpeciesScripts.target]
    cases entry i h.extra.proxies with
    | none => rfl
    | some next =>
      cases next with
      | none => rfl
      | some j => exact ih j

def resolve (i : ObjectId) : Code (Option ObjectId) :=
  .read fun h => target i h.nodes.length

theorem resolved (i h) : Reads h (resolve i) (SpeciesScripts.resolve h i) :=
  target_effect i _ h

def brand (i : ObjectId) : ResultCode Bool :=
  (resolve i).bind fun
  | none => .done .typeError
  | some base => .read fun h =>
    insist (h.node base).isSome (.done (.normal (h.extra.arrays.contains base)))

theorem brand_effect (i h) : effect (brand i) h = isArray h i := by
  rw [brand,isArray]
  apply (resolved i h).then_do
  intro v
  cases v with
  | none => rfl
  | some j =>
    rw [effect]
    exact allowed fun _ => rfl

def has (i : ObjectId) (k : Key) : ResultCode Bool :=
  (resolve i).bind fun
  | none => .done .typeError
  | some base => .read fun h => fetch (search h base k h.nodes.length)
    fun hit => .done (.normal hit.isSome)

theorem has_effect (i k h) : effect (has i k) h = SpeciesScripts.has h i k := by
  rw [has,SpeciesScripts.has]
  apply (resolved i h).then_do
  intro v
  cases v with
  | none => rfl
  | some j =>
    rw [effect]
    exact Reads.visit fun _ => rfl

end JsProof.Test262.SpeciesScripts.SpeciesFlow
