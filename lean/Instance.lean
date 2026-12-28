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

macro "checkTicket" : tactic => `(tactic| replayTicket program tickets)

def echo : IO Unit := IO.println ("data " ++ (Lean.Json.mkObj [
  ("allProved", .bool (allProved tickets)),
  ("declarations", Lean.toJson (program.map JsProof.Function.json)),
  ("tickets", Lean.toJson (tickets.map Ticket.json))]).compress)

end Checked
