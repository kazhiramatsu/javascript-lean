import JModelForInCarry
import Test262ForInReturn

/-!
Run a counter instruction, then the catch and finally stages in
order. The completion after cleanup, rather than the attempted exit,
determines whether the trailing statement is reachable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ForInRegion
open Test262 Test262.ForOf
open Objects (Heap)
open Flow.Linear (Code effect)

abbrev World := Heap Counters
abbrev Stage := Exit × Counters

def applyTo (op : Counters → Stage) : Code World Exit :=
  .read fun h => .write {h with extra := (op h.extra).2} (.done (op h.extra).1)

def assigned (k : Values.Text) : Code World Unit :=
  .read fun h => .write {h with extra := h.extra.put (.text k)} (.done ())

def instruction (act : Act) : Code World Exit := applyTo fun s => act.run s

def recover (handler : Option Act) (e : Exit) : Code World Exit :=
  applyTo fun s => ForOf.handler handler (e,s)

def cleanup (fin : Option Act) (e : Exit) : Code World Exit :=
  applyTo fun s => onExit fin (e,s)

def handle : Region → Code World Exit
  | .direct act => instruction act
  | .guarded act handler fin fail =>
    (instruction act).bind fun attempted =>
    (recover handler attempted).bind fun caught =>
    (cleanup fin caught).bind fun e => .done (followed (e.fill (some .undef)) (.raised fail))

theorem op_effect (op : Counters → Stage) (h : World) :
    effect (applyTo op) h = some ((op h.extra).1,{h with extra := (op h.extra).2}) := rfl

theorem handle_effect (r : Region) (h : World) :
    effect (handle r) h = some ((r.eval h.extra).1,{h with extra := (r.eval h.extra).2}) := by
  cases r with
  | direct a => rfl
  | guarded a b c e =>
    rw [handle,Flow.Linear.sequence,instruction,op_effect]
    dsimp only [Bind.bind,Option.bind]
    rw [Flow.Linear.sequence,recover,op_effect]
    dsimp only [Bind.bind,Option.bind]
    rw [Flow.Linear.sequence,cleanup,op_effect]
    rfl

def execute (r : Region) : ForInCarry.Actions Counters := fun k =>
  (assigned k).bind fun _ => handle r

theorem models (place : ForInReturn.Place) (v : Scalar) :
    ForInCarry.Models (execute (ForInReturn.region v place)) (ForInReturn.act place v) := by
  intro k h
  rw [execute,Flow.Linear.sequence,assigned,effect,effect,effect]
  exact handle_effect _ _

end JsProof.JSCert.Registered.ForInRegion
