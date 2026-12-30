import Test262IntlFallbackRead
import Test262IntlFallbackUnwrap
import Test262IntlFallbackDescriptor

/-!
The optional clause is an explicit parameter. An implementation that
does not implement it fails the required constructor observation for
every source. The feature check has to precede the original execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFallback
open Values Objects


open Intl.Legacy (Family)
open IntlLegacy (receiverId receiverValue createdId withBoth)
open IntlConstruction (proto)

def feature (f : Family) (r : Realm) (enabled : Bool) : Prop :=
  invoke f r enabled = some (.normal receiverValue,result r f)

structure Disabled (f : Family) (r : Realm) : Prop where
  fresh : invoke f r false = some (.normal inside,withBoth f)
  differs : inside ≠ receiverValue
  empty : ∃ o, (withBoth f).node createdId = some o ∧ o.ownKeys = []
  failed : ¬ feature f r false
  noProxy : ∀ h {A} (k : ObjectId → List Objects.Value → GeneratorMeta.Store → Option (Outcome Unit A)),
    Intl.Legacy.method (Trap.ops r) false f (slots f true) Trap.proxy [] h k = some (.typeError,h)

theorem disabled (f : Family) (r : Realm) : Disabled f r := by
  have link := chained f r
  refine ⟨link.disabled,link.distinctIds,⟨ConstructorRealm.instanceObject proto,?_,rfl⟩,?_,?_⟩
  · cases f <;> kernel_rfl
  · intro yes
    have eq := link.disabled.symm.trans yes
    cases eq
  · intro h A k
    exact Intl.Legacy.rejects (o:=Trap.ops r) (f:=f) (slots:=slots f true) (enabled:=false)
      (v:=Trap.proxy) (h:=h) (u:=h) (x:=Trap.proxy) rfl (Trap.completed f r).unbranded k

def Action.check : Action → Bool
  | .proxy kind => decide (Trap.symbolType (.symbol Realm.current.id) = some kind)
  | .distinct inner => decide (inner = description)
  | _ => true

def verify (which : Variant) (p : Program) :=
  decide (which = p.action.variant) && decide (p.label = description) && p.action.check

def Consequence (enabled : Bool) (f : Family) : Action → Prop
  | .proxy kind => Trap.Completed f .current ∧ Trap.symbolType (.symbol Realm.current.id) = some kind
  | .details => FoundSymbol f .current ∧ CheckedDescriptor f .current
  | .distinct inner => FoundSymbol f .current ∧ feature f .foreign enabled ∧ Chained f .foreign ∧
      FoundSymbol f .foreign ∧ inner = description ∧ Realm.current.symbol ≠ Realm.foreign.symbol
  | .someKey | .present => FoundSymbol f .current

structure Passed (enabled : Bool) (which : Variant) (p : Program) : Prop where
  variant : which = p.action.variant
  label : p.label = description
  enabledHere : feature p.family .current enabled
  chain : Chained p.family .current
  symbols : Separate
  assertions : Consequence enabled p.family p.action

theorem impliesEnabled {enabled which p} (done : Passed enabled which p) : enabled = true := by
  cases enabled with
  | true => rfl
  | false => exact False.elim ((disabled _ _).failed done.enabledHere)

theorem verified {which p} (ok : verify which p = true) (enabled : Bool) :
    Passed enabled which p ↔ enabled = true := by
  refine ⟨impliesEnabled,?_⟩
  intro on
  subst enabled
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨which,label⟩,observed⟩ := ok
  refine ⟨which,label,(chained _ _).same,chained _ _,separate,?_⟩
  cases p with
  | mk f act _ =>
    cases act with
    | proxy kind => exact ⟨Trap.completed _ _,of_decide_eq_true observed⟩
    | someKey | present => exact found _ _
    | details => exact ⟨found _ _,descriptor _ _⟩
    | distinct inner =>
      exact ⟨found _ _,(chained _ _).same,chained _ _,found _ _,of_decide_eq_true observed,
        by decide⟩

end JsProof.Test262.IntlFallback
