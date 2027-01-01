import FlowClassOrdinarySet
import Test262ComputedPowerAction

/-! The VM requests numeric operations from an arbitrary fixed policy
    and method calls from the profile's closure table. Function identities
    index that table. They are not additional ordinary heap nodes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedPower.PowerFlow
open Values (Number Text Datum)
open Objects (Object Descriptor Key)
open Flow (Runs)
open Flow.OrdinaryAccess
open Flow.Effect (Implements)

inductive Binary where
  | add | sub | mul | div | pow

def Binary.apply (ops : Policy) : Binary → Number → Number → Number
  | .add => ops.add
  | .sub => ops.subtract
  | .mul => ops.multiply
  | .div => ops.divide
  | .pow => ops.power

inductive Request where
  | binary (op : Binary) (x y : Number)
  | format (explicit : Bool) (x : Number)
  | call (id : Nat) (self : Val) (args : List Val)

abbrev Reply := Objects.Completion Val
abbrev Code := Flow.Plan Store Request Reply

def expand (l : Layout) (ops : Policy) : Flow.Expansion Store Request Reply
  | .binary op x y => .done (.normal (number (op.apply ops x y)))
  | .format _ x => .done (.normal (.primitive (.text (ops.format x))))
  | .call id self args =>
    .read fun h =>
    let out := calls l id self args h
    .write out.2 (.done out.1)

abbrev machine (l ops) := Flow.plain (expand l ops)

def fire : Flow.OrdinaryAccess.Dispatcher Unit Request Reply :=
  fun id self args => .send (.call id self args)

theorem dispatch (l ops) : Flow.OrdinaryAccess.Dispatches (machine l ops) fire (calls l) := by
  intro id self args
  apply Implements.send (fun _ => trivial)
  intro h out t
  dsimp only [machine,Flow.plain,expand]
  rw [Runs.read_iff,Runs.write_iff,Runs.done_iff,Option.some.injEq]
  have pair : ∀ a b : Objects.Outcome Unit Val,
      (a.1 = b.1 ∧ a.2 = b.2) ↔ a = b := by
    rintro ⟨_,_⟩ ⟨_,_⟩
    exact (Prod.mk.injEq ..).to_iff.symm
  exact pair (calls l id self args h) (out,t)

def binary (op : Binary) (x y : Number) : Code Number :=
  (.send (.binary op x y) : Code Reply).bind fun
    | .normal (.primitive (.number n)) => .done n
    | _ => .blocked "invalid arithmetic reply"

def format (explicit : Bool) (n : Number) : Code Text :=
  (.send (.format explicit n) : Code Reply).bind fun
    | .normal (.primitive (.text s)) => .done s
    | _ => .blocked "invalid formatting reply"

theorem binary_run (l ops op x y h) :
    Runs (machine l ops) (binary op x y) h (op.apply ops x y) h :=
  Runs.bind_iff.mpr ⟨_,_,Runs.send_iff.mpr ⟨trivial,.done ..⟩,.done ..⟩

theorem format_run (l ops explicit n h) :
    Runs (machine l ops) (format explicit n) h (ops.format n) h :=
  Runs.bind_iff.mpr ⟨_,_,Runs.send_iff.mpr ⟨trivial,.done ..⟩,.done ..⟩

end JsProof.Test262.ComputedPower.PowerFlow
