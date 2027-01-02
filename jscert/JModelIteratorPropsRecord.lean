import JModelIteratorPropsDiscover
import FlowIntrinsicSnapshot
import FlowClassLinearClosed

/-!
Descriptor observations use the ordinary descriptor allocation plan. Resolving the prototype precedes the allocation, so missing or wrong prototypes never allocate a record.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorClients
open Test262 Objects
open GeneratorMeta (V key flag Probe ascii)
open IteratorTrace (Cell Memory Response data root arrayProto)
open IteratorPlan (iterProto iterCtor staticRead)
open IteratorProps (Site realm)
open IteratorReceipt (result result_iff)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect store store_effect store_iff store_bind store_then
  store_read store_write store_fetch store_test update_eq insist fetch emit emit_effect)

open Flow.Linear (closed)
open IntrinsicPlans (snapshot)
open GeneratorMeta (repack)

theorem pointwise {S A : Type} {p : Code S A} {s : S} {expected : Option (A × S)}
    (ok : ∀ a t, Ends p s a t ↔ expected = some (a,t)) : effect p s = expected := by
  cases hit : effect p s with
  | none =>
    cases eq : expected with
    | none => rfl
    | some pair =>
      obtain ⟨a,t⟩ := pair
      cases hit.symm.trans (Flow.Linear.trace_iff.mp ((ok a t).mpr eq))
  | some pair =>
    obtain ⟨a,t⟩ := pair
    exact ((ok a t).mp (Flow.Linear.trace_iff.mpr hit)).symm

def record (site : Site) : Code Memory ObjectId :=
  .read fun h =>
    fetch (IteratorShape.readPrototype h iterCtor) fun i =>
      insist (decide (i = iterProto)) (closed (snapshot i root site.key))

theorem record_iff {site : Site} {h t : Memory} {i : ObjectId} :
    Ends (record site) h i t ↔ IteratorProps.record h site = some (i,t) := by
  rw [record,relation,Flow.Runs.read_iff]
  cases read : IteratorShape.readPrototype h iterCtor with
  | none =>
    constructor
    · intro h; cases h
    · intro h; obtain ⟨_,bad,_⟩ := GeneratorMeta.unpack h; cases read.symm.trans bad
  | some owner =>
    rw [fetch,← relation,AsyncMachine.checked,decide_eq_true_iff,relation,
      Flow.Linear.closed_iff (sys := IntrinsicPlans.system),IntrinsicPlans.snapshot_iff]
    constructor
    · rintro ⟨rfl,got⟩
      exact repack read (repack (by rw [decide_eq_true rfl]; rfl) (repack got rfl))
    · intro ok
      have actual := (IteratorProps.recorded ok).2
      obtain ⟨_,hit,tail⟩ := GeneratorMeta.unpack ok
      cases Option.some.inj (read.symm.trans hit)
      obtain ⟨_,guarded,_⟩ := GeneratorMeta.unpack tail
      have same := of_decide_eq_true (GeneratorMeta.guarded guarded)
      exact ⟨same,by rw [same]; exact actual⟩

theorem record_eq (site : Site) (h : Memory) :
    effect (record site) h = IteratorProps.record h site :=
  pointwise fun _ _ => record_iff

end JsProof.JSCert.Registered.IteratorClients
