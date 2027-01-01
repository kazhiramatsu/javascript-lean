import FlowClassOrdinarySet
import FlowClassLinearFallback
import FlowLinearQuery
import FlowLinearStore
import Test262PromiseSurfaceAccess

/-!
Use the actual receiver for the species getter. Ordinary property
operations share the getter plan for inspection and destructive probes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseSurfaceComposition
open PromiseSurface
open Objects (ObjectId Key)
open GeneratorMeta (Store key)
open Flow.Linear
open Flow.Linear.Query (eval)



def fire : Flow.OrdinaryAccess.Dispatcher Unit Empty Empty :=
  fun id v _ => .done (if id == getter then .normal v else .typeError)

theorem dispatches : Flow.OrdinaryAccess.Dispatches machine fire access := by
  intro id v args h r t
  rw [Flow.Linear.runs_iff]
  dsimp only [fire,access]; cases (id == getter) <;> rfl

def read (i : ObjectId) (k : Key) (fuel : Nat) :=
  Flow.OrdinaryAccess.get fire i k (.object i) fuel

theorem read_eq (i : ObjectId) (k : Key) (fuel : Nat) (h : Store) :
    effect (read i k fuel) h = Objects.get access h i k (.object i) fuel :=
  Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.get_iff dispatches i k (.object i) fuel) h

def slotValue (h : World) (i : ObjectId) (k : Key) : Query.Op V :=
  (isolate h.heap (read i k 12)).bind fun
    | (.normal v,_) => .done v
    | _ => .blocked "normal read required"

theorem slot_eq (h : World) (i : ObjectId) (k : Key) :
    eval (slotValue h i k) = get h i k := by
  rw [slotValue,Query.bind,Query.run,read_eq,PromiseSurface.get]
  cases Objects.get access h.heap i k (.object i) 12 with
  | none => rfl
  | some pair => obtain ⟨r,t⟩ := pair; cases r <;> rfl

def construct (h : World) : Query.Op (Bool × World) :=
  insist (h.helpers == .ctor && (h.role ctor).callable) <|
    if !(h.role ctor).constructible then .done (false,h)
    else (slotValue h ctor (key "prototype")).bind fun
      | .object parent => .done (true,(h.fresh .plain {prototype := some parent}).2)
      | _ => .blocked "bad prototype"

theorem construct_eq (h : World) : eval (construct h) = helperTrial h := by
  rw [construct,Query.test,helperTrial]
  cases (h.helpers == .ctor && (h.role ctor).callable) with
  | false => rfl
  | true =>
    cases (h.role ctor).constructible with
    | false => rfl
    | true =>
      rw [show (!true) = false by rfl,ite_eq_right (by decide : ¬false = true),
        show (guard (true = true) : Option Unit) = some () by rfl]
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Query.bind,slot_eq]
      cases get h ctor (key "prototype") with
      | none => rfl
      | some a => cases a <;> rfl

end JsProof.Test262.PromiseSurfaceComposition
