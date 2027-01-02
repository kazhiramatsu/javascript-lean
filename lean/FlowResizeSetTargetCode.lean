import FlowResizeSetTargetAction
import FlowResizeSetSourceCode

/-! Recompute the row after each command. The bound check uses the
selected target view's current length, but the physical base index
also includes the view's starting offset. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetTarget
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open IteratorResize (Region extent)
open IteratorResizeEdit (cell pack unpackCells)
open IteratorRegrow (Views)
open TypedRABSetTarget (Packet Command Argument Expected full)
open TypedRABSetSource (toIndex)
open TypedResizeComposition (snapshot snapshot_iff)
variable {e : Element} {r : Region} {le : Bool} {b t : Block} {xs ys p q : Packet}
  {x : Option Nat} {arg : Argument} {exit : Expected} {table : Views}
  {op : Command} {ops : List Command}
open Flow.Linear (effect isolate)
open Flow.Linear.Query (eval)
open TypedRABSetTarget (admitted copy invoke)

def copyRow (r : Region) (p xs : Packet) (x : Option Nat) (exit : Expected) : Code Unit Packet :=
  if toIndex x ≤ 10 ∧ xs.length ≤ 10 ∧ admitted xs = true then
    match r.length p.length with
    | none => .blocked "invalid target for array copy"
    | some n =>
      if toIndex x+xs.length ≤ n then
        if exit = .returns then ResizeSetSource.splice xs (r.offset+toIndex x) 0 p
        else .blocked "missing exception"
      else if exit = .range then .done p else .blocked "unexpected range error"
  else .blocked "unsupported offset or array contents"

theorem copy_eq (r : Region) (p xs : Packet) (x : Option Nat) (exit : Expected) :
    eval (copyRow r p xs x exit) = copy r p xs x exit := by
  unfold copyRow copy
  by_cases allowed : toIndex x ≤ 10 ∧ xs.length ≤ 10 ∧ admitted xs = true
  · rw [ite_eq_left allowed,ite_eq_left allowed]
    cases r.length p.length with
    | none => rfl
    | some n =>
      dsimp only
      by_cases fits : toIndex x+xs.length ≤ n
      · rw [ite_eq_left fits,ite_eq_left fits]
        cases exit with
        | returns => exact ResizeSetSource.splice_eq _ _ _ _
        | _ => rfl
      · rw [ite_eq_right fits,ite_eq_right fits]
        cases exit <;> rfl
  · rw [ite_eq_right allowed,ite_eq_right allowed];rfl

def call (r : Region) (p : Packet) (arg : Argument) (x : Option Nat) (exit : Expected) :
    Code Unit Packet :=
  match arg with
  | .array xs => copyRow r p xs x exit
  | .proxy =>
    if toIndex x ≤ 10 ∧ r.length p.length = none ∧ exit = .type then .done p
    else .blocked "unsupported proxy call"

theorem call_eq (r : Region) (p : Packet) (arg : Argument) (x : Option Nat) (exit : Expected) :
    eval (call r p arg x exit) = invoke r p arg x exit := by
  cases arg with
  | array => exact copy_eq _ _ _ _ _
  | proxy =>
    rw [call,invoke]
    by_cases expected : toIndex x ≤ 10 ∧ r.length p.length = none ∧ exit = .type
    · rw [ite_eq_left expected,ite_eq_left expected];rfl
    · rw [ite_eq_right expected,ite_eq_right expected];rfl

def result (table : Views) (p : Packet) : Command → Code Unit Packet
  | .resize n => if n ≤ 8 then .done (pack ((unpackCells p).after n))
                 else .blocked "unsupported resize"
  | .call name arg x exit => call (table.get name) p arg x exit
  | .check ys => if p = ys then .done p else .blocked "unexpected packet"

theorem result_eq (table : Views) (p : Packet) (op : Command) :
    eval (result table p op) = TypedRABSetTarget.step table p op := by
  cases op with
  | call => exact call_eq _ _ _ _ _
  | resize n =>
    rw [result,TypedRABSetTarget.step]
    by_cases small : n ≤ 8
    · rw [ite_eq_left small,ite_eq_left small];rfl
    · rw [ite_eq_right small,ite_eq_right small];rfl
  | check ys =>
    rw [result,TypedRABSetTarget.step]
    by_cases same : p = ys
    · rw [ite_eq_left same,ite_eq_left same];rfl
    · rw [ite_eq_right same,ite_eq_right same];rfl

def command (table : Views) (op : Command) : Code Packet Unit :=
  .read fun p =>
    (isolate () (result table p op)).bind fun out => .write out.1 (.done ())

theorem command_iff : Runs machine (command table op) p () q ↔
    TypedRABSetTarget.step table p op = some q := by
  rw [Flow.Linear.runs_iff,command,effect,Flow.Linear.sequence,Flow.Linear.isolate_eq,
    Flow.Linear.Query.result,result_eq]
  cases TypedRABSetTarget.step table p op with
  | none => constructor <;> intro h <;> cases h
  | some row => constructor <;> intro h <;> cases h <;> rfl

end JsProof.Test262.ResizeSetTarget
