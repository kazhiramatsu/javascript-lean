import Test262Reflexivity
import Test262DynamicOptionModule
import Test262DynamicOptionInterrupt

/-!
Closed Script argument contexts. A normal zero-statement function and an uninitialized var each produce undefined. The for initializer evaluates its in test on a fresh empty object before a literal false condition. The generator and the async function suspend before import. Record receipt of the exact argument intrinsic to each resumption. Project only observable get-trap calls into the user's log.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOption.Load
open Values

inductive Form where
  | omitted | plain | awaitName | yieldName | initialize | yielding | awaiting
  | filtered
  | logging (count : Nat) (name : Text)
  | both (other : Text) (expected : Number)
  deriving Repr

structure Program where
  form : Form
  path : Text
  expected : Number
  deriving Repr

def Form.allowed (strict : Bool) : Form → Bool
  | .yieldName => !strict
  | _ => true

def undefined := Options.raw (.scalar .undef)

-- The only query made of the ordinary Object.prototype is "test262".
-- Retain that key's empty projection in a fresh realm.
def emptyObject : Heap := ⟨[{prototype := some 1},{}],[]⟩

def testIn : Option Options := do
  let hit ← Objects.search emptyObject 0 (.string (ascii "test262")) 2
  let left := Datum.flag hit.isSome
  return .raw (.scalar (if left.truth then left else .undef))

theorem shortCircuit : testIn = some undefined := rfl

inductive Phase where
  | ready (o : Options)
  | suspended (yielded : Datum)
  | waiting (awaited : Datum)
  deriving Repr

def Form.begin : Form → Option Phase
  | .omitted => some (.ready .omitted)
  | .plain | .both .. => some (.ready .plain)
  | .initialize => testIn.map .ready
  | .yielding => some (.suspended .undef)
  | .awaiting => some (.waiting .undef)
  | .awaitName | .yieldName => some (.ready undefined)
  | .filtered => some (.ready (.proxy .filtered))
  | .logging .. => some (.ready (.proxy .json))

-- The generator has not assigned its promise at the first next().
-- Its next resume supplies the value of the yield expression.
structure Suspension where
  phase : Phase
  promise : Async.Value
  store : Interrupt.Store
  deriving Repr

def pause (s : Interrupt.Store) (f : Form) : Option Suspension := do
  return ⟨← f.begin,.scalar .undef,s⟩

def Suspension.resume (p : Suspension) (sent : Datum) : Option Options :=
  match p.phase with
  | .ready o => some o
  | .suspended .undef => do
    guard (Async.Value.same p.promise (.scalar .undef))
    return .raw (.scalar sent)
  | .waiting v => some (.raw (.scalar v))
  | _ => none

theorem unassigned (s : Interrupt.Store) (v : Datum) :
    ∃ p, pause s .yielding = some p ∧ p.phase = .suspended .undef ∧
      p.promise = .scalar .undef ∧ p.store = s ∧
      p.resume v = some (.raw (.scalar v)) :=
  ⟨_,rfl,rfl,rfl,rfl,rfl⟩

def Form.log : Form → Log
  | .filtered => [.keys,.descriptor hiddenKey,.descriptor absentKey]
  | .logging .. => [.keys,.descriptor typeKey,.read typeKey]
  | _ => []

def reads : Log → List Text
  | [] => []
  | .read (.string s) :: events => s :: reads events
  | _ :: events => reads events

def Form.sync (log : Log) : Form → Bool
  | .logging count key =>
    Harness.same (.number (.ofNat (reads log).length)) (.number (.ofNat count)) &&
      decide ((reads log).head? = some key)
  | _ => true

def Form.extraAssertions : Form → Nat
  | .logging .. => 2
  | .yielding => 1
  | _ => 0

def Program.requests (p : Program) : Nat :=
  match p.form with
  | .both .. => 2
  | _ => 1

def Program.assertions (p : Program) : Nat := p.form.extraAssertions + p.requests

def Program.first (p : Program) : Option Call := do
  let suspended ← pause {} p.form
  return ⟨.text p.path,← suspended.resume .undef⟩

def second (other : Text) : Call := ⟨.text other,.field (.scalar .undef)⟩

theorem both_empty (name : Text) :
    Call.evaluate ⟨.text name,.plain⟩ = some (.request name [],[]) ∧
      (second name).evaluate = some (.request name [],[]) := ⟨rfl,rfl⟩

theorem skip_symbols (name : Text) :
    Call.evaluate ⟨.text name,.proxy .filtered⟩ =
      some (.request name [],Form.filtered.log) := by
  have eq : (fun n => Call.evaluate ⟨.text n,.proxy .filtered⟩) =
      (fun n => some (.request n [],Form.filtered.log)) := by kernel_rfl
  exact congrFun eq name

theorem read_once (name : Text) :
    Call.evaluate ⟨.text name,.proxy .json⟩ =
      some (.request name [(ascii "type",ascii "json")],
        [.keys,.descriptor typeKey,.read typeKey]) := by
  have eq : (fun n => Call.evaluate ⟨.text n,.proxy .json⟩) =
      (fun n => some (.request n [(ascii "type",ascii "json")],
        [.keys,.descriptor typeKey,.read typeKey])) := by kernel_rfl
  exact congrFun eq name

end JsProof.Test262.DynamicOption.Load
