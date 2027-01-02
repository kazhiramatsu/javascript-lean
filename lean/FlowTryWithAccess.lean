import FlowTryWithVisibility

/-!
The record selected by identifier resolution is retained. Rechecking
its property after an effectful unscopables lookup permits disappearance.
Strict failures preserve the exact state after that lookup.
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

def missing (c : Env.Context S) {A : Type} : Action S A :=
  .read fun h =>
    let (err,t) := c.referenceError h
    .write t (.done (.throwValue err))

def getBinding (c : Env.Context S) (id : ObjectId) : Action S V :=
  (search c id).bind fun found =>
    if found.isSome then get c.calls id (.string c.name)
    else if c.strict then missing c else .done (.normal .undef)

theorem getBinding_eq (c : Env.Context S) (id : ObjectId) (h : Heap S) :
    effect (getBinding c id) h = Env.getBinding c h id := by
  rw [getBinding,sequence,search_eq,Env.getBinding]
  cases Objects.search h id (.string c.name) h.nodes.length with
  | none => rfl
  | some found =>
    cases found with
    | none =>
      dsimp only [Option.map,Bind.bind,Option.bind,Option.isSome,Bool.false_eq_true,ite_false]
      cases c.strict <;> rfl
    | some d =>
      change effect (get c.calls id (.string c.name)) h = _
      rw [get_eq]
      dsimp only [Option.map,Bind.bind,Option.bind,Option.isSome]
      cases Objects.get c.calls h id (.string c.name) (.object id) h.nodes.length <;> rfl

def load (c : Env.Context S) (id : ObjectId) (withScope : Bool) : Action S (Env.Record × V) :=
  Flow.ObjectEffect.next (getBinding c id) fun value => .done (.normal (.object id withScope,value))

theorem load_eq (c : Env.Context S) (id : ObjectId) (withScope : Bool) (h : Heap S) :
    effect (load c id withScope) h = Env.read c h (some (.object id withScope)) := by
  rw [load,Flow.ObjectEffect.next,sequence,getBinding_eq,Env.read]
  cases Env.getBinding c h id with
  | none => rfl
  | some pair =>
    obtain ⟨result,t⟩ := pair
    cases result <;> rfl

def putBinding (c : Env.Context S) (id : ObjectId) (v : V) : Action S Unit :=
  (search c id).bind fun found =>
    if !found.isSome && c.strict then missing c
    else .read fun h =>
      (Flow.OrdinaryAccess.set (fire c.calls) id (.string c.name)
        v (.object id) h.nodes.length).bind fun answer => .read fun t =>
        .done (setResult c.strict (answer,t)).1

theorem putBinding_eq (c : Env.Context S) (id : ObjectId) (v : V) (h : Heap S) :
    effect (putBinding c id v) h = Env.putBinding c h id v := by
  rw [putBinding,sequence,search_eq,Env.putBinding]
  cases Objects.search h id (.string c.name) h.nodes.length with
  | none => rfl
  | some found =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    cases !found.isSome && c.strict with
    | true => rfl
    | false =>
      rw [ite_eq_right (by decide),effect,sequence,implementation_eq
        (Flow.OrdinaryAccess.set_iff (models c.calls) ..)]
      cases Objects.set c.calls h id (.string c.name) v (.object id) h.nodes.length with
      | none => rfl
      | some pair =>
        obtain ⟨result,t⟩ := pair
        cases result <;> rfl

end JsProof.Test262.WithEnvironment
