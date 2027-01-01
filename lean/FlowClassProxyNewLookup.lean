import FlowClassInspectThen
import FlowClassCommandGuard
import FlowClassLinearScope
import FlowClassJournal
import Test262ProxyCreateLinks

/-! Resolve a reference before consulting any cell. A shape query
    accesses only the permanent call and constructor capabilities. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyCreate.NewFlow
open Objects
open GeneratorMeta (V key str flag)
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

abbrev Code := Flow.Linear.Code World

def resolve : Ref → Code Entity
  | .ctor => .done .ctor
  | .factory => .done .factory
  | .named x => .read fun s => fetch (binding x s.vars) .done
  | .proxy x => .read fun s => fetch (binding x s.vars) fun
    | .record i => .done (.proxy i)
    | _ => .blocked "record required"
  | .revoke x => .read fun s => fetch (binding x s.vars) fun
    | .record i => .done (.revoker i)
    | _ => .blocked "record required"

theorem resolved (r s) : Reads s (resolve r) (s.resolve r) := by
  cases r with
  | named x => exact Reads.take (binding x s.vars)
  | proxy x | revoke x =>
    rw [resolve,Reads,effect,World.resolve]
    cases binding x s.vars with
    | none => rfl
    | some v => cases v <;> rfl
  | _ => rfl

def object : ObjectExpr → Code Entity
  | .reference r => resolve r
  | .empty => .done .empty
  | .data k s => .done (.data k s)
  | .function => .done .function
  | .indirectEval => .done .eval
  | .append s => .done (.append s)

theorem object_effect (e s) : Reads s (object e) (s.object e) := by
  cases e with
  | reference => exact resolved ..
  | _ => rfl

def operand : Argument → Code (Option Entity)
  | .primitive _ => .done none
  | .object x => (object x).bind fun a => .done (some a)

theorem operand_effect (a s) : Reads s (operand a) (s.operand a) := by
  cases a with
  | primitive => rfl
  | object x => exact (object_effect x s).map (k := some)

def lookupCell (i : Nat) : Code Cell :=
  .read fun s => fetch (cell s.cells i) .done

theorem lookup_cell (i s) : Reads s (lookupCell i) (cell s.cells i) := Reads.take _

def shape : Entity → Code Shape
  | .function | .ctor => .done .constructor
  | .eval | .factory | .revoker _ => .done .callable
  | .proxy i => (lookupCell i).bind fun c => .done c.shape
  | _ => .done .ordinary

theorem shape_effect (v s) : Reads s (shape v) (s.shape v) := by
  cases v with
  | proxy i => exact (lookup_cell i s).map (k := Cell.shape)
  | _ => rfl

end JsProof.Test262.ProxyCreate.NewFlow
