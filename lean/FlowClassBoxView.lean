import FlowClassBoxDisplay

/-! Dispatch each supported observation. Except for valueOf these are
    read-only. Retain data-only lookup, own-property checks and
    inheritance as separate instructions. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectBox.BoxFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def onObject (v : V) (op : ObjectId → Code V) : Code V :=
  match v with
  | .object i => op i
  | _ => .blocked "expected an object"

def has (i : ObjectId) (k : Key) : Code V :=
  .read fun h =>
  fetch (h.node i) fun o =>
  insist (o.own (key "hasOwnProperty")).isNone <|
  insist (decide (k = Assign.lengthKey ∨ k = key "prototype")) <|
  .done (flag (o.own k).isSome)

def query (v : V) : View → Code V
  | .typeOf => .read fun h => .done (typeof h v)
  | .negate => .done (flag (!truth v))
  | .truth => .done (flag (truth v))
  | .stringify => render v
  | .constructor => target v true
  | .method => target v false
  | .toString => showValue false v
  | .toLocaleString => showValue true v
  | .inherits b | .instanceOf b => hasPrototype b v
  | .valueOf => unbox v
  | .prototype => onObject v (fun i => load i (key "prototype"))
  | .lookup k => onObject v (fun i => direct i k)
  | .hasOwn k => onObject v (fun i => has i k)
  | .invoke => onObject v (fun i => .read fun h => fetch (functionResult h i) .done)

theorem readonly_query (v op h) (notValue : op ≠ .valueOf) :
    Reads h (query v op) (inspect h op v) := by
  have proto : ∀ b, Reads h (hasPrototype b v) (inspect h (.inherits b) v) := by
    unfold Reads
    intro b
    rw [hasPrototype_effect]
    dsimp only [inspect,Option.bind_eq_bind]
    cases inherits h b v <;> rfl
  cases op with
  | valueOf => exact False.elim (notValue rfl)
  | typeOf | negate | truth => rfl
  | stringify => exact rendered v h
  | constructor | method => exact target_effect ..
  | toString | toLocaleString => exact shows ..
  | inherits b | instanceOf b => exact proto b
  | prototype =>
    cases v with
    | object i => exact load_effect ..
    | _ => rfl
  | lookup k =>
    cases v with
    | object i => exact direct_effect ..
    | _ => rfl
  | hasOwn k =>
    cases v with
    | object i =>
      change Reads h (has i k) (inspect h (.hasOwn k) (.object i))
      change Reads h (fetch (h.node i) _) _
      dsimp only [inspect]
      apply Reads.fetch
      intro o
      apply Reads.insist
      apply Reads.insist
      rfl
    | _ => rfl
  | invoke =>
    cases v with
    | object i =>
      change Reads h (fetch (functionResult h i) .done) (functionResult h i)
      cases functionResult h i <;> rfl
    | _ => rfl

theorem query_effect (v op h) : effect (query v op) h = view h op v := by
  have eval : ∀ op, op ≠ .valueOf →
      view h op v = (inspect h op v).map fun a => (a,h) := by
    intro k ne
    have same : ∀ f : Option V, (do return (← f,h)) = f.map fun a => (a,h) :=
      fun f => by cases f <;> rfl
    cases k <;> first | exact False.elim (ne rfl) | exact same (inspect h _ v)
  cases op <;> first
    | exact unbox_effect v h
    | exact (show effect (query v _) h = _ from readonly_query v _ h (by intro e; cases e)).trans
        (eval _ (by intro e; cases e)).symm

end JsProof.Test262.ObjectBox.BoxFlow
