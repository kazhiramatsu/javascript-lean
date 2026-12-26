import ValueProtocol
import ValueFileClassification
import ValueTicketBudget
import Lean.Elab.Term

/- The elaborator proposes intermediate results from private data files.
   The kernel checks each equality against the corresponding pure function.
   No user text is elaborated as Lean, including on certificate replay. -/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

open JsProof.Values
namespace CheckedValues

def file := include_str "module.txt"
def source := include_str "source.mjs"
def spec := include_str "contract.json"

deriving instance Lean.ToExpr for Spec.Entry

elab "valueTokens%" : term => do
  let (_, src, _) ← readInputs
  match Source.lexAll src with
  | .error d => throwError d.code
  | .ok ts => return Lean.toExpr ts

elab "valueEntries%" : term => do
  let (name, _, contract) ← readInputs
  match Spec.parseAll name contract with
  | .error d => throwError d.code
  | .ok cs => return Lean.toExpr cs

elab "valueSnapshot%" : term => do
  let (name, src, contract) ← readInputs
  match frontend name src contract with
  | .error d => throwError d.code
  | .ok p => return Lean.toExpr (p, p.map ticket)

def tokens : Source.Tokens := valueTokens%
def entries : List Spec.Entry := valueEntries%
def snapshot : Program × List Ticket := valueSnapshot%
def program := snapshot.1
def tickets := snapshot.2

theorem lexed : Source.lexAll source = .ok tokens := by rfl
theorem parsed : Source.consumeAll tokens = .ok (program.map Function.toDecl) := by rfl
theorem specified : Spec.parseAll file spec = .ok entries := by rfl
theorem linked : link (program.map Function.toDecl) entries = .ok program := by rfl

theorem binding : Bound file source spec program :=
  JsProof.Values.binding (frontend_of_stages (Source.parseAll_of_stages lexed parsed) specified linked)

theorem reduced : program.map ticket = tickets := by rfl

theorem module_claims : FromSource file source spec tickets :=
  source_claims binding reduced

theorem small : source.utf8ByteSize ≤ 9007199254740991 := by decide +kernel

theorem file_result :
    (tickets.all Ticket.proved = true ↔ Verified file source spec) ∧
    (tickets.any Ticket.refuted = true ↔ FileHas file source spec
      (fun f => Pure f ∧ ∃ x, Counterexample f x)) ∧
    (tickets.any Ticket.blocked = true ↔ FileHas file source spec
      (fun f => ∃ x, Admits f x ∧ ∃ key, Exec (concrete x) f.body (.prototype key))) ∧
    (tickets.any Ticket.empty = true ↔ FileHas file source spec
      (fun f => ¬ ∃ x, Admits f x)) ∧
    (∀ t ∈ tickets, t.answer ≠ .unsupported ∧ t.answer ≠ .unresolved) :=
  ⟨module_claims.all_proved_iff small, module_claims.counterexample_iff small,
    module_claims.lookup_iff small, module_claims.any_empty_iff small,
    module_claims.classified small⟩

theorem minimum : SourceBudget file source spec tickets :=
  module_claims.maximum small

def echo : IO Unit := IO.println ("data " ++ (Lean.Json.mkObj [
  ("file", .str file), ("source", .str source), ("spec", .str spec),
  ("result", resultJson program tickets)]).compress)

end CheckedValues

#print axioms CheckedValues.binding
#print axioms CheckedValues.reduced
#print axioms CheckedValues.module_claims
#print axioms CheckedValues.file_result
#print axioms CheckedValues.minimum
#eval CheckedValues.echo
