import Test262StringCastState

/-! All arguments are pure references or literals, read before
dispatch. The assertion's expected result is consulted after the
invocation, including its actual heap and conversion history. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCast
open Objects
open Strings.Replacement (Mode Request)
open Values (Text)
open StringCallback (Expected Trace)

structure Application where
  mode : Mode
  receiver : Atom
  pattern : Atom
  replacement : Atom
  deriving Repr, Lean.ToExpr

def Application.run (a : Application) (x : Frame) : Option Trace := do
  let self ← a.receiver.read x
  let search ← a.pattern.read x
  let extra ← a.replacement.read x
  Strings.Replacement.dispatch .es2025 (ops x.methods) ⟨a.mode,self,search,extra⟩ x.heap

structure Ran (x : Frame) (a : Application) (out : Trace) : Prop where
  listed : StringReplace.Listed a.mode
  dispatch : ∃ self search extra, a.receiver.read x = some self ∧
    a.pattern.read x = some search ∧ a.replacement.read x = some extra ∧
    Strings.Replacement.Dispatched .es2025 (ops x.methods) ⟨a.mode,self,search,extra⟩ x.heap out
  effects : History x.heap out.heap

theorem ran {a : Application} (ok : a.run x = some out) : Ran x a out := by
  obtain ⟨self,lhs,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨search,arg,tail⟩ := Assign.bind_some_iff.mp more
  obtain ⟨extra,rhs,done⟩ := Assign.bind_some_iff.mp tail
  have call := Strings.Replacement.dispatch_iff.mp done
  exact ⟨StringReplace.listed _,⟨self,search,extra,lhs,arg,rhs,call⟩,history call⟩

inductive Goal where
  | text (localName : String) (s : Text)
  | error
  | typeError
  deriving Repr, Lean.ToExpr

def Goal.expected : Goal → Expected
  | .text _ s => .text s
  | .error => .harness
  | .typeError => .typeError

def compare (x : Frame) (a : Application) (goal : Goal) : Option Frame := do
  let t ← a.run x
  let u := {x with heap := t.heap}
  if StringCallback.observe t goal.expected then
    match goal,t.result with
    | .text name _, .normal s => return u.write name (.primitive (.text s))
    | .error,.throwValue _ | .typeError,.typeError => return u
    | _,_ => none
  else none

def Compared (x : Frame) (a : Application) (goal : Goal) (result : Frame) :=
  ∃ t, Ran x a t ∧ StringCallback.Observed t goal.expected ∧
    let u := {x with heap := t.heap}
    match goal with
    | .text name s => result = u.write name (.primitive (.text s)) ∧
        result.heap.extra.read name = some (.primitive (.text s))
    | _ => result = u

theorem compared (ok : compare x a goal = some result) : Compared x a goal result := by
  obtain ⟨t,done,tail⟩ := Assign.bind_some_iff.mp ok
  dsimp only at tail
  split at tail
  next valid =>
    have proof := StringCallback.observed valid
    refine ⟨t,ran done,proof,?_⟩
    cases goal with
    | text name s =>
      cases proof with
      | normal hit =>
        rw [hit] at tail
        cases tail
        exact ⟨rfl,read_back ..⟩
    | error =>
      cases proof with
      | harness hit _ => rw [hit] at tail;cases tail; rfl
    | typeError =>
      cases proof with
      | error hit => rw [hit] at tail;cases tail; rfl
  next => cases tail

end JsProof.Test262.StringCast
