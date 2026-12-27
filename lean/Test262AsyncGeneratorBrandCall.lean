import Test262AsyncGeneratorBrandSlots
import Test262AsyncEdgeComplete

/-!
All three native methods first create a promise capability. With an incompatible receiver they reject it with a fresh TypeError and return the promise. The immediate then allocates the child and schedules the rejection reaction. The numerical exception identity is in the ordinary object domain, distinct from promise ids and Test262Error ids.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
open Async (Outcome)

inductive Site where
  | inspect (index : Nat) (expected : Target)
  | collect (index : Nat)
  | pass
  | done
  deriving Repr, DecidableEq

abbrev Ops := List (AsyncEdge.Op Site)
abbrev Job := Async.Job Site
abbrev Tasks := Async.State Site

def request (i : Nat) := i+i
def child (i : Nat) := request i+1
def fault (i : Nat) : Outcome := .rejected (.object i)

def rejection (i : Nat) (target : Target) : Ops :=
  [.alloc,.settle (request i) (fault i),.alloc,.on (request i) (.inspect i target)]

def Call.invoke (c : Call) (i : Nat) : Option Ops := do
  let (method,call) ← c.method.dispatch
  guard (method = c.method.functionId)
  guard (call = 10)
  match validate none c.receiver.layout with
  | .typeError => some (rejection i c.expected)
  | _ => none

theorem Call.issues (c : Call) (i : Nat) :
    c.invoke i = some (rejection i c.expected) := by
  obtain ⟨m,v,x⟩ := c
  cases m <;>
    change (match validate none v.layout with
      | .typeError => some (rejection i x)
      | _ => none) = some (rejection i x) <;>
    rw [incompatible]

def probe (i : Nat) (x : Target) : Job := (.inspect i x,fault i)

def Call.Observed (c : Call) (i : Nat) (js : List Job) : Prop :=
  c.method.dispatch = some (c.method.functionId,10) ∧
  validate none c.receiver.layout = .typeError ∧
  c.invoke i = some (rejection i c.expected) ∧
  probe i c.expected ∈ js ∧ (c.expected = .type ∨ c.expected = .error)

end JsProof.Test262.AsyncGeneratorBrand
