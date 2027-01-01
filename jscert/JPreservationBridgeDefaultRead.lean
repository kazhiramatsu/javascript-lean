import JPreservationBridgeDefaultLayout

/-!
Split the exact AST into two case lists and a single default arm.
The suffix reader rejects another default. The shared grammar checks
all tokens and disallows bare continue even in unreachable branches.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.DefaultCases
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar Law Linked)
open Switch (Exact)
open JsProof.Test262.Completions.Flow (evaluation_grows)
open Cases
open Switch.Defaults

def parts : (xs : Entries) → Option (Image (fun p : Parts => clauses p.index) xs)
  | [] => none
  | (none,p) :: xs => do
    let d ← segment p
    let tail ← rows xs
    return ⟨⟨[],d.val,tail.val⟩,by
      conv => lhs; rw [d.property,tail.property]
      rfl⟩
  | (some v,p) :: xs => do
    let key ← selector v
    let body ← segment p
    let rest ← parts xs
    return ⟨⟨⟨key.val,body.val⟩ :: rest.val.left,rest.val.middle,rest.val.right⟩,by
      conv => lhs; rw [key.property,body.property,rest.property]
      rfl⟩

def Split.read : (s : Statement) → Option (Image (fun x : Split => x.layout.statement) s)
  | .switchOn v xs => do
    let key ← selector v
    let sectioned ← DefaultCases.parts xs
    return ⟨⟨key.val,sectioned.val⟩,by
      conv => lhs; rw [key.property,sectioned.property]
      rfl⟩
  | _ => none

def withDefault : Decoder Split := ⟨Split.layout,Split.read,fun p => p.valid⟩

def complete := Cases.complete.merge withDefault.grammar.fragment
def allAgreement := complete.classify

theorem complete_sound (bridge : Projects (Execution.Derives cfg)) : complete.Sound cfg :=
  Fragment.Sound.merge (Cases.complete_sound bridge) (withDefault.sound bridge)

theorem prior_unchanged {strict : Bool} {a : Assertion} {b : Bool}
    (found : Cases.allAgreement strict a = some b) : allAgreement strict a = some b := by
  unfold Cases.allAgreement at found
  simp only [allAgreement,complete,Fragment.merge,found]

end JsProof.JSCert.Typed.Invariant.Script.Comparison.DefaultCases
