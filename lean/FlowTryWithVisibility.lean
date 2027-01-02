import FlowAnnexIterationPull
import FlowClassOrdinarySet
import ObjectCompoundEnv

/-!
Ordinary object environment records. ES5 HasBinding in an object
environment performs HasProperty. Modern with environments additionally
read Symbol.unscopables and, if object-valued, its property for this
name. Each getter uses the current heap and its own receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.WithEnvironment
open Flow.Linear
open Objects (ObjectId Key Heap Completion)
open Objects.Compound (Env.Context Env.Record)
open Objects.Compound
open AnnexIteration (read read_eq fire models)
variable {S : Type}
abbrev Action (S A : Type) := Code (Heap S) (Objects.Completion A)
abbrev V := Objects.Value

def get (call : Objects.Calls S) (id : ObjectId) (k : Key) : Action S V :=
  .read fun h => read call id k (.object id) h.nodes.length

theorem get_eq (call : Objects.Calls S) (id : ObjectId) (k : Key) (h : Heap S) :
    effect (get call id k) h = Objects.get call h id k (.object id) h.nodes.length :=
  read_eq ..

def visible (c : Env.Context S) (id : ObjectId) : Action S Bool :=
  Flow.ObjectEffect.next (get c.calls id (.symbol c.unscopables)) fun
    | .object mask =>
      Flow.ObjectEffect.next (get c.calls mask (.string c.name)) fun blocked =>
        .done (.normal (!Objects.Properties.truthy blocked))
    | _ => .done (.normal true)

theorem visible_eq (c : Env.Context S) (id : ObjectId) (h : Heap S) :
    effect (visible c id) h = Env.visible c h id := by
  rw [visible,Flow.ObjectEffect.next,sequence,get_eq,Env.visible]
  cases Objects.get c.calls h id (.symbol c.unscopables) (.object id) h.nodes.length with
  | none => rfl
  | some pair =>
    obtain ⟨answer,t⟩ := pair
    cases answer with
    | normal value =>
      cases value with
      | object i =>
        dsimp only [Bind.bind,Option.bind,Flow.ObjectEffect.continueWith]
        rw [Flow.ObjectEffect.next,sequence,get_eq]
        dsimp only [chain,Option.bind,Objects.Outcome.bind]
        cases Objects.get c.calls t i (.string c.name) (.object i) t.nodes.length with
        | none => rfl
        | some p =>
          obtain ⟨result,u⟩ := p
          cases result <;> rfl
      | _ => rfl
    | _ => rfl

def search (c : Env.Context S) (id : ObjectId) : Code (Heap S) (Option Objects.Found) :=
  .read fun h => Flow.OrdinaryAccess.lookup id (.string c.name) h.nodes.length

theorem search_eq (c : Env.Context S) (id : ObjectId) (h : Heap S) :
    effect (search c id) h =
      (Objects.search h id (.string c.name) h.nodes.length).map fun found => (found,h) := by
  rw [search,effect,implementation_eq (Flow.OrdinaryAccess.lookup_iff ..)]

def has (c : Env.Context S) (id : ObjectId) (withScope : Bool) : Action S Bool :=
  (search c id).bind fun found =>
    if !found.isSome then .done (.normal false)
    else if withScope then visible c id else .done (.normal true)

theorem has_eq (c : Env.Context S) (id : ObjectId) (withScope : Bool) (h : Heap S) :
    effect (has c id withScope) h = Env.has c h (.object id withScope) := by
  rw [has,sequence,search_eq,Env.has]
  cases Objects.search h id (.string c.name) h.nodes.length with
  | none => rfl
  | some found =>
    cases found with
    | none => rfl
    | some d =>
      cases withScope with
      | false => rfl
      | true =>
        change effect (visible c id) h = _
        rw [visible_eq]
        dsimp only [Bind.bind,Option.bind]
        cases Env.visible c h id <;> rfl

end JsProof.Test262.WithEnvironment
