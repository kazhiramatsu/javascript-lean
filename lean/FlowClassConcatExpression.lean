import FlowClassConcatCall

/-! Resolve object references on the heap left by the preceding expression.
    Loading an indexed result can itself call an accessor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ConcatScripts.ConcatFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.ObjectEffect (next chain)
open Flow.Effect (Implements)
open SearchEffects.HookFlow (term term_effect load load_effect)
open SearchEffects (bindName matchesError project)

open RangeScripts.RangeFlow (value value_effect)

def indexed (v : V) (k : Nat) (instanceKind : CallbackScripts.Instance) : Code V :=
  match v with
  | .object i => (value i (Assign.indexKey k)).bind fun item => .read fun t =>
    fetch (instanceKind.test t item) fun b => .done (ArrayCallback.boolean b)
  | _ => .blocked "index on non-object"

theorem indexed_effect (v n kind h) : effect (indexed v n kind) h = indexTest h v n kind := by
  cases v with
  | object i =>
    rw [indexed,indexTest]
    apply receiving (value_effect i (Assign.indexKey n) h)
    intro item t
    dsimp only [effect]
    apply Reads.visit
    intros
    rfl
  | _ => rfl

def expression : Expr → Code V
  | .input arg => input arg
  | .invoke c => result c
  | .instanceOf c n kind => (result c).bind fun v => indexed v n kind
  | .proto name => .read fun h => fetch (SearchEffects.lookup h name) fun
    | .object i => fetch (h.node i) fun o =>
      .done (match o.prototype with | none => .primitive .null | some id => .object id)
    | _ => .blocked "prototype base"
  | .own name k => EditScripts.EditFlow.expression (.own name k)
  | .tag name => EditScripts.EditFlow.expression (.tag name)
  | .brand name => EditScripts.EditFlow.expression (.brand name)

theorem expression_effect (e h) : effect (expression e) h = e.eval h := by
  cases e with
  | input arg => exact input_effect arg h
  | invoke c => exact result_effect c h
  | instanceOf c n kind =>
    rw [expression,Expr.eval]
    apply receiving (result_effect c h)
    exact fun v t => indexed_effect v n kind t
  | proto name =>
    rw [expression,effect,Expr.eval]
    apply Reads.visit
    intro v
    cases v with
    | object =>
      apply Reads.visit
      intros
      rfl
    | _ => rfl
  | own name k => exact EditScripts.EditFlow.expression_effect (.own name k) h
  | tag name => exact EditScripts.EditFlow.expression_effect (.tag name) h
  | brand name => exact EditScripts.EditFlow.expression_effect (.brand name) h

theorem computes {e v h t} : Runs machine (expression e) h v t ↔ Computes h e v t := by
  rw [Flow.Linear.runs_iff,expression_effect,expr_iff]

def compatible : V → Code ObjectId
  | .object i => insist (decide (i ≠ ArrayScripts.arrayCtor)) (.done i)
  | _ => .blocked "not an object"

def place : Place → Code ObjectId
  | .base x => (term x).bind compatible
  | .ctor name => .read fun h => fetch (SearchEffects.lookup h name) fun
    | .object i => (value i ctorKey).bind compatible
    | _ => .blocked "constructor base"

theorem place_effect (p h) : effect (place p) h = p.eval h := by
  cases p with
  | base x =>
    rw [place,Place.eval]
    apply receiving (term_effect x h)
    intro v t
    cases v with
    | object =>
      rw [compatible]
      apply EditScripts.EditFlow.require
      intros
      rfl
    | _ => rfl
  | ctor name =>
    rw [place,effect,Place.eval]
    apply Reads.visit
    intro v
    cases v with
    | object i =>
      apply receiving (value_effect i ctorKey h)
      intro ctor t
      cases ctor with
      | object =>
        rw [compatible]
        apply EditScripts.EditFlow.require
        intros
        rfl
      | _ => rfl
    | _ => rfl

end JsProof.Test262.ConcatScripts.ConcatFlow
