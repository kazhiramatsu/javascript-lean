import JModelProxyNamesClient

/-! Object.keys ignores symbols before invoking any descriptor
operation. A string contributes exactly when that report is enumerable.
The accessor itself is never called by this plan. -/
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
open Test262.ProxyNames (Collected)
open ProxyChange (methods)
open ProxyTransit (successes)

abbrev Filter := Flow.Linear.Code (Heap Memory) (List Key)

def collect (i : ObjectId) : List Key → Filter
  | [] => .done []
  | .symbol _ :: rest => collect i rest
  | .string k :: rest =>
    (successes (ProxyCommit.own (Test262.ProxyUpdate.ops .pair links)
      methods 3 (.string k) i)).bind fun d =>
      (collect i rest).bind fun ys =>
        .done (if d.any Descriptor.enumerable then Key.string k :: ys else ys)

theorem collected :
    Runs machine (collect i xs) h ys t ↔ Collected i h xs ys t := by
  constructor
  · induction xs generalizing h ys with
    | nil => intro run; cases run; exact .done
    | cons k xs ih =>
      cases k with
      | symbol => exact fun run => .symbol (ih run)
      | string k =>
        intro run
        obtain ⟨d,u,hit,rest⟩ := Runs.bind_iff.mp run
        obtain ⟨ys,v,more,finish⟩ := Runs.bind_iff.mp rest
        cases finish
        exact .descriptor ((ProxyCommit.own_iff
          (ProxyChange.implements .pair links) 3 (.string k) i).mp
          (ProxyTransit.succeeded.mp hit)) (ih more)
  · intro seen
    induction seen with
    | done => exact .done
    | symbol _ ih => exact ih
    | @descriptor k h d u xs ys t got _ ih =>
      exact Runs.bind_iff.mpr ⟨_,_,ProxyTransit.succeeded.mpr
        ((ProxyCommit.own_iff (ProxyChange.implements .pair links) 3 _ i).mpr got),
          Runs.bind_iff.mpr ⟨_,_,ih,.done⟩⟩

theorem enumerable_only (ran : Runs machine (collect i xs) h ys t) :
    ∀ k ∈ ys, (∃ text, k = .string text) ∧ k ∈ xs := by
  have done := collected.mp ran
  clear ran
  induction done with
  | done => intro k bad; cases bad
  | symbol _ ih =>
    intro k hit
    exact ⟨(ih k hit).1,.tail _ (ih k hit).2⟩
  | @descriptor _ _ _ _ _ _ _ got rest ih =>
    intro k hit
    split at hit
    · cases hit with
      | head => exact ⟨⟨_,rfl⟩,.head _⟩
      | tail _ seen => exact ⟨(ih _ seen).1,.tail _ (ih _ seen).2⟩
    · exact ⟨(ih _ hit).1,.tail _ (ih _ hit).2⟩

end JsProof.JSCert.Registered.ProxyListing
