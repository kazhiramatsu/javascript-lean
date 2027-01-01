import FlowGeneratorMetaCall

/-!
Evaluate child expressions before inspecting the resulting heap.
An immediate field access retains the base for a call. A reference
stored in a binding loses that receiver on its subsequent read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorMetaComposition
open Values (Datum)
open Objects (ObjectId Object Key Descriptor)
open GeneratorMeta (World V Seen Term Role Frame Body Field Command Event Probe Trial)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open GeneratorMeta (plain flag key)

def wrap (x : Code V) : Code Seen := x.bind fun v => .done ⟨v,none⟩

def field (r : Seen) (k : Key) : Code Seen :=
  match r.value with
  | .object i => .read fun t => fetch (t.data i k) fun v => .done ⟨v,some i⟩
  | _ => .blocked "object base required"

def call (r : Seen) (args : List Datum) : Code Seen :=
  match r.value with
  | .object i => wrap (invoke i r.receiver args)
  | _ => .blocked "function object required"

def construct (x : String) (args : List Datum) : Code Seen :=
  .read fun h => fetch (h.read x) fun
    | .object i =>
      match h.role i with
      | .generatorCtor => wrap (dynamic args)
      | _ => .blocked "generator constructor expected"
    | _ => .blocked "constructor reference expected"

def has (direct : Bool) (r : Seen) (k : Key) : Code Seen :=
  match r.value with
  | .object i => .read fun h =>
      let next := fetch (h.has i k) fun b => .done (⟨flag b,none⟩ : Seen)
      if direct then fetch (h.heap.node i) fun obj =>
        insist (obj.own (key "hasOwnProperty")).isNone next
      else next
  | _ => .blocked "object base required"

def instanceTest (x y : Seen) : Code Seen :=
  match y.value with
  | .object i => .read fun h => fetch (h.instanceTest x.value i) fun b => .done ⟨flag b,none⟩
  | _ => .blocked "constructor operand expected"

def eval (hint : String) : Term → Code Seen
  | .datum d => .done ⟨.primitive d,none⟩
  | .binding x => .read fun h => fetch (h.read x) fun v => .done ⟨v,none⟩
  | .functionCtor => .done ⟨.object GeneratorMeta.functionCtor,none⟩
  | .symbol => .read fun h => .write {h with symbol := h.symbol+1} (.done ⟨.symbol h.symbol,none⟩)
  | .ordinary => wrap (object (ordinary hint))
  | .generator explicitName b => wrap (object (generator (explicitName.getD hint) {body := b}))
  | .literal item => wrap (literal item)
  | .field e k => (eval "" e).bind fun r => field r k
  | .call e args => (eval "" e).bind fun r => call r args
  | .construct x args => construct x args
  | .inspect op e => (eval "" e).bind fun r =>
      wrap (.action (fun t => t.inspect op r.value) "metadata query")
  | .has direct e k => (eval "" e).bind fun r => has direct r k
  | .different a b => (eval "" a).bind fun x => (eval "" b).bind fun y =>
      .done ⟨flag (!GeneratorMeta.strict x.value y.value),none⟩
  | .instanceOf a b => (eval "" a).bind fun x => (eval "" b).bind (instanceTest x)

theorem wrap_eq (x : Code V) (s : World) :
    effect (wrap x) s = (effect x s >>= fun r => plain r.1 r.2) := by
  rw [wrap,Flow.Linear.sequence]
  rfl

theorem field_eq (r : Seen) (s : World) (k : Key) :
    effect (field r k) s = (do
      let .object i := r.value | none
      return (⟨← s.data i k,some i⟩,s)) := by
  rw [field]
  cases r.value with
  | object i => dsimp only [effect]; cases s.data i k <;> rfl
  | _ => rfl

theorem call_eq (r : Seen) (s : World) (args : List Datum) :
    effect (call r args) s = (do
      let .object i := r.value | none
      let (v,u) ← s.apply i r.receiver args
      plain v u) := by
  rw [call]
  cases r.value with
  | object i =>
    dsimp only
    rw [wrap_eq,invoke_eq]
  | _ => rfl

theorem construct_eq (name : String) (args : List Datum) (s : World) :
    effect (construct name args) s = (Term.construct name args).eval s "" := by
  rw [construct,effect,Term.eval]
  rcases s.read name with _|v
  · rfl
  cases v with
  | object i =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind]
    cases s.role i with
    | generatorCtor =>
      dsimp only
      rw [wrap_eq,dynamic_eq]
      cases s.dynamic args <;> rfl
    | _ => rfl
  | _ => rfl

end JsProof.Test262.GeneratorMetaComposition
