import JModelImmutableMachine
import Test262TypedOtherSet
import FlowTypedStorageRead

/-!
Read the target index and only then choose the receiver-side operation.
A missing target index skips both receiver operations. An own blocker
prevents a definition. Both cases leave the receiver state unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedOtherRoute
open Test262 Objects Test262.TypedOtherSet
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open TypedArrayIndexComposition (descriptor descriptor_eq)
variable {S : Type} {s t : S} {a : Snapshot} {n : Values.Number}
  {r : Receiver S} {m : TypedOtherSet.Action} {v : Objects.Value}
  {key : Key} {id : ObjectId} {b : Bool}

def choose (a : Snapshot) (n : Values.Number) (r : Receiver S) :
    Code S TypedOtherSet.Action :=
  Flow.Linear.ask (descriptor a n) fun
    | none => .done .skip
    | some _ => .read fun s => .done (action (r.own s))

theorem choose_eq : effect (choose a n r) s = some (select a n r s,s) := by
  rw [choose,Flow.Linear.ask_eq,descriptor_eq,select]
  cases a.descriptor n <;> rfl

def define (r : Receiver S) (v : Objects.Value) : TypedOtherSet.Action → Code S Bool
  | .skip => .done true
  | .deny => .done false
  | .create => .action (fun s => r.define s (create v)) "receiver creation"
  | .update => .action (fun s => r.define s (update v)) "receiver update"

theorem define_iff : Ends (define r v m) s b t ↔ perform r s v m = some (b,t) := by
  cases m with
  | create | update => exact ImmutableMachine.action
  | _ => rw [AsyncMachine.relation,Flow.Linear.runs_iff]; rfl

def route (a : Snapshot) (key : Key) (n : Values.Number) (id : ObjectId)
    (v : Objects.Value) (r : Receiver S) : Code S (TypedOtherSet.Action × Bool) :=
  Flow.Linear.require (TypedArrayIndex.route key = some (.numeric n)) <|
  Flow.Linear.require (id ≠ a.record.id) <|
    (choose a n r).bind fun mode =>
      (define r v mode).bind fun ok => .done (mode,ok)

theorem route_iff :
    Ends (route a key n id v r) s (m,b) t ↔ Routed a key n id v r s m b t := by
  rw [route,AsyncMachine.relation,Flow.Linear.require_iff,Flow.Linear.require_iff,
    TypedArrayIndex.classified_iff,Flow.Linear.runs_iff,Flow.Linear.sequence,choose_eq,
    Option.bind_eq_bind,Option.bind_some]
  dsimp only
  rw [Flow.Linear.sequence]
  constructor
  · rintro ⟨tag,different,ran⟩
    cases done : effect (define r v (select a n r s)) s with
    | none => rw [done] at ran; cases ran
    | some pair =>
      obtain ⟨val,u⟩ := pair
      rw [done] at ran
      cases ran
      exact ⟨tag,different,selected_iff.mp rfl,
        define_iff.mp (AsyncMachine.relation.mpr (Flow.Linear.runs_iff.mpr done))⟩
  · intro routed
    have chosen := selected_iff.mpr routed.chosen
    rw [chosen,Flow.Linear.runs_iff.mp (AsyncMachine.relation.mp (define_iff.mpr routed.result))]
    exact ⟨routed.classified,routed.different,rfl⟩

theorem missed (tag : TypedArrayIndex.Classified key (.numeric n))
    (other : id ≠ a.record.id) (absent : ∀ i, ¬TypedArrayIndex.Valid a.record n i) :
    Ends (route a key n id v r) s (.skip,true) s :=
  route_iff.mpr ⟨tag,other,.skip absent,rfl⟩

theorem refused (tag : TypedArrayIndex.Classified key (.numeric n))
    (other : id ≠ a.record.id) (valid : TypedArrayIndex.Valid a.record n i)
    (seen : r.own s = some d) (stop : action (some d) = .deny) :
    Ends (route a key n id v r) s (.deny,false) s :=
  route_iff.mpr ⟨tag,other,stop ▸ (Selected.data valid seen),rfl⟩

end JsProof.JSCert.Registered.TypedOtherRoute
