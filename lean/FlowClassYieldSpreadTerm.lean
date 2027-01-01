import FlowClassYieldSpreadResume
import FlowClassYieldSpreadIff

/-! Named reads and each data-property selection use the same environment.
    Array and record inputs are allocated before the generator resumes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.YieldSpread.YieldFlow
open Values (Datum Text)
open Objects (ObjectId)
open Flow.Linear (Code Cell emit effect machine sequence fetch insist lookup test
  isolate isolate_eq)

def path : V → List Access → Code State V
  | v,[] => .done v
  | .object i,a :: rest => .read fun s =>
    fetch (s.data.heap.node i) fun o =>
    fetch (o.own a.key) fun
      | .data v .. => path v rest
      | _ => .blocked "accessor in data selection"
  | _,_ => .blocked "non-object in data selection"

theorem path_effect (v p s) :
    effect (path v p) s = (project s.data v p).map fun a => (a,s) := by
  induction p generalizing v with
  | nil => rfl
  | cons a rest ih =>
    cases v with
    | primitive _ | symbol _ => rfl
    | object i =>
      rw [path,effect,project]
      cases s.data.heap.node i with
      | none => rfl
      | some o =>
        dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
        cases o.own a.key with
        | none => rfl
        | some d =>
          cases d with
          | data v _ _ _ => exact ih v
          | _ => rfl

def term : Term → Code State V
  | .datum v => .done (.primitive v)
  | .read x p => .read fun s => fetch (s.lookup x) fun v => path v p
  | .keyCount x p => .read fun s => fetch (s.lookup x) fun v => (path v p).bind fun
    | .object i => .read fun t => fetch (t.data.heap.node i) fun o =>
      .done (.primitive (.number (.ofNat (o.ownKeys.filter (enumerable o)).length)))
    | _ => .blocked "expected object for key count"

theorem term_effect (t s) :
    effect (term t) s = (Term.eval s t).map fun a => (a,s) := by
  cases t with
  | datum _ => rfl
  | read x p =>
    rw [term,effect,Term.eval]
    cases s.lookup x with
    | none => rfl
    | some v => exact path_effect v p s
  | keyCount x p =>
    rw [term,effect,Term.eval]
    cases s.lookup x with
    | none => rfl
    | some v =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,path_effect]
      cases project s.data v p with
      | none => rfl
      | some u =>
        cases u with
        | primitive _ | symbol _ => rfl
        | object i =>
          dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,effect]
          cases s.data.heap.node i <;> rfl

def input : Input → Code State (V × Data)
  | .term t => (term t).bind fun v => .read fun s => .done (v,s.data)
  | .array xs => .read fun s =>
    (isolate s.data (array xs)).bind fun pair => .done (.object pair.1,pair.2)
  | .object xs => .read fun s =>
    (isolate s.data (object xs)).bind fun pair => .done (.object pair.1,pair.2)

theorem input_effect (i s) :
    effect (input i) s = (Input.eval s i).map fun a => (a,s) := by
  cases i with
  | term t =>
    rw [input,sequence,term_effect,Input.eval]
    cases Term.eval s t <;> rfl
  | array xs =>
    rw [input,effect,sequence,isolate_eq,array_effect,Input.eval]
    cases s.data.array xs <;> rfl
  | object xs =>
    rw [input,effect,sequence,isolate_eq,object_effect,Input.eval]
    cases s.data.object xs <;> rfl

end JsProof.Test262.YieldSpread.YieldFlow
