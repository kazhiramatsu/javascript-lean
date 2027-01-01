import FlowClassOrdinaryGet
import FlowClassLinearFallback
import FlowLinearStore
import Test262PromiseLiftSpecies

/-!
A constructor read is visible before the descriptor search. Getter calls
record the receiver, including when the getter throws. Species lookup
continues only on a normal object result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseLiftComposition
open PromiseLift
open Objects (ObjectId)
open Flow.Linear (Code effect store machine expansion fetch insist)


abbrev Call := Flow.ObjectEffect.Code Effects Empty Empty Val

def fire : Flow.OrdinaryAccess.Dispatcher Effects Empty Empty :=
  fun id receiver _ => .read fun h =>
    .write (log h (.access id receiver)) <|
      .done (if id == getter then .normal receiver
        else if id == poison then .throwValue (.object errorId) else .typeError)

theorem dispatches : Flow.OrdinaryAccess.Dispatches machine fire calls := by
  intro id v args h result t
  rw [Flow.Linear.runs_iff]
  dsimp only [fire,calls]
  cases (id == getter) <;> cases (id == poison) <;> rfl

def access (id : ObjectId) (key : Objects.Key) (v : Val) : Call :=
  .read fun h => .write (log h (.read key v))
    (Flow.OrdinaryAccess.get fire id key v 4)

theorem access_eq (id : ObjectId) (key : Objects.Key) (v : Val) (h : Heap) :
    effect (access id key v) h = read h id key v :=
  Flow.Linear.effect_of_implements
    (Flow.OrdinaryAccess.get_iff dispatches id key v 4) (log h (.read key v))

theorem next_eq {x : Call} {k : Val → Call} {f : Val → Heap → ResultOf Val}
    (hk : ∀ v h, effect (k v) h = f v h) (h : Heap) :
    effect (Flow.ObjectEffect.next x k) h = resume (effect x h) f := by
  rw [Flow.ObjectEffect.next,Flow.Linear.sequence]
  cases effect x h with
  | none => rfl
  | some p =>
    obtain ⟨r,t⟩ := p
    cases r with
    | normal v => exact hk v t
    | _ => rfl

def classify (v : Val) : Call := .action (select v) "species"

def selectOf (v : Val) : Call :=
  match v with
  | .object id => Flow.ObjectEffect.next (access id speciesKey v) classify
  | .primitive .undef => .done (.normal defaultCtor)
  | _ => .done .typeError

theorem select_eq (v : Val) (h : Heap) : effect (selectOf v) h = choose v h := by
  cases v with
  | object id =>
    rw [selectOf,next_eq (k := classify) (f := select)
      (fun x t => Flow.Linear.action (select x) "species" t),access_eq]
    rfl
  | primitive p => cases p <;> rfl
  | symbol _ => rfl

def lookup (base : ObjectId) (v : Val) : Call :=
  Flow.ObjectEffect.next (access base ctorKey v) selectOf

theorem lookup_eq (base : ObjectId) (v : Val) (h : Heap) :
    effect (lookup base v) h = species h base v := by
  rw [lookup,next_eq select_eq,access_eq]; rfl

end JsProof.Test262.PromiseLiftComposition
