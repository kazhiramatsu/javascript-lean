import Protocol
import Lean.Elab.Term

/- Fixed checker. The names below are private snapshot files, and their
   contents are always data. Only the literal inputs enter the binding
   theorem. Reification is a suggestion, validated by kernel reduction. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

open JsProof

namespace Checked

def file := include_str "module.txt"
def source := include_str "source.mjs"
def spec := include_str "contract.json"

elab "parsedProgram%" : term => do
  let (name, src, contract) ← readInputs
  match frontend name src contract with
  | .ok p => return Lean.toExpr p
  | .error d => throwError d.code

elab "submittedTickets%" : term => do
  match readTickets (← IO.FS.readFile "tickets.json") with
  | .ok ts => return Lean.toExpr ts
  | .error d => throwError d

def program : Program := parsedProgram%
def tickets : List Ticket := submittedTickets%

theorem binding : Bound file source spec program := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, (by intro h; cases h), ?_⟩
  exact checkNames (by decide +kernel) (by decide +kernel) rfl rfl

-- Split by zero/nonzero for BigInt and both boolean values, then replay
-- the actual machine. Ground reductions are themselves kernel-checked.
macro "checkInputs" : tactic => `(tactic| (
  repeat' (intro x; first | (by_cases h : (x : Int) = 0 <;> try subst x) | cases x)
  all_goals simp (config := {ground := true}) only [
    ForInputs, CheckAt, condition, interpret, expected, atIndex, Value.eqv, decide_false,
    Bool.not_false, Bool.not_true, ↓reduceIte, Option.map_some, program, tickets, start,
    List.zip_cons_cons, run, tick, List.lookup, Value.truth, ne_eq,
    not_false_eq_true, decide_true, lookup, List.find?, enter, List.reverse_cons,
    List.reverse_nil, List.cons_append, List.nil_append, calculate, stop, AllAllowed, Allowed, Admits,
    Typed, List.map_cons, Value.kind, List.map_nil, and_self, true_and, and_true, ResultOK,
    Int.tdiv_one, Int.zero_tdiv, Int.neg_neg, Int.add_zero, Int.zero_add, Int.sub_zero,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.sub_self, Int.neg_eq_zero, *]
))

macro "checkTicket" : tactic => `(tactic| (
  refine certify ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ?_ ?_
  · checkInputs
  · first | exact True.intro | exact ⟨rfl, by decide +kernel⟩
))

def echo : IO Unit := IO.println ("data " ++ (Lean.Json.mkObj [
  ("allProved", .bool (allProved tickets)),
  ("declarations", Lean.toJson (program.map JsProof.Function.json)),
  ("tickets", Lean.toJson (tickets.map Ticket.json))]).compress)

end Checked
