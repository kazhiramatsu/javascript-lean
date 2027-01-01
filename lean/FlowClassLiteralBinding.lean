import FlowLinearIsolate
import FlowClassCommandAfter
import FlowClassLinearFallback
import FlowClassLinearScope
import FlowClassOrdinarySet
import FlowClassPrototypeWalk
import Test262ObjectLiteral

/-! The initial script reserves its globals before evaluating any
    literal. A callback parameter takes precedence over a global of
    the same name. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 11000
namespace JsProof.Test262.ObjectLiteral.LiteralFlow
open Values (Datum Text)
open Objects
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate

abbrev Code := Flow.Linear.Code Store
abbrev Answer := Objects.Completion V

def reserve : List Statement → Code Object
  | [] => .done ordinary
  | s::ss => (reserve ss).bind fun o =>
    match s with
    | .declare x _ => .done (o.put (key x) (.data .undef true true false))
    | _ => .done o

theorem reserve_effect (ss h) :
    effect (reserve ss) h = some (reserved ss,h) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [reserve,sequence,ih]; cases s <;> rfl

def setup (ss : List Statement) : Code Unit :=
  (reserve ss).bind fun globalObject =>
  .write ⟨[rootObject,globalObject,{},{}],{}⟩ (.done ())

theorem setup_effect (ss h) :
    effect (setup ss) h = some ((),initial ss) := by
  rw [setup,sequence,reserve_effect]
  rfl

def readName (x : String) : Code V :=
  .read fun h =>
  fetch (h.node global) fun o =>
  match o.own (key x) with
  | some (.data v true true false) => .done v
  | _ => .blocked "missing global variable"

theorem read_effect (x h) : Reads h (readName x) (lookup h x) := by
  rw [readName,lookup,Reads,effect]
  apply Reads.fetch
  intro o
  cases o.own (key x) with
  | none => rfl
  | some d =>
    cases d with
    | data _ w e c => cases w <;> cases e <;> cases c <;> rfl
    | accessor => rfl

def save (x : String) (v : V) : Code Unit :=
  .read fun h =>
  fetch (h.node global) fun o =>
  match o.own (key x) with
  | some (.data _ true true false) =>
    .write (h.setNode global (o.put (key x) (.data v true true false))) (.done ())
  | _ => .blocked "unbound assignment"

theorem saved (x v h) : effect (save x v) h = (bind h x v).map receipt := by
  rw [save,effect,bind]
  apply found
  intro o
  cases o.own (key x) with
  | none => rfl
  | some d =>
    cases d with
    | data _ w e c => cases w <;> cases e <;> cases c <;> rfl
    | accessor => rfl

def ref (arg : Option String) (actual : V) : Ref → Code V
  | .value d => .done (.primitive d)
  | .name x => if arg = some x then .done actual else readName x

theorem ref_effect (arg actual r h) : Reads h (ref arg actual r) (r.eval h arg actual) := by
  cases r with
  | value => rfl
  | name x =>
    rw [ref,Ref.eval]
    by_cases same : arg = some x
    · rw [ite_eq_left same,ite_eq_left same]
      rfl
    rw [ite_eq_right same,ite_eq_right same]
    exact read_effect x h

end JsProof.Test262.ObjectLiteral.LiteralFlow
