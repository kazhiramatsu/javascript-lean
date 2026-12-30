import ObjectIntlDurationStyles

/-!
Read string-valued plain data options, unspecified fields and exact
integral fractionalDigits. Unsupported coercions yield none. Explicit
RangeError branches are distinct from an unsupported projection.
Validation is performed after reading the display, even for conflicts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Styles
open Values (Text Number)
open Digits.Access (peek)
open Options (ascii)
open Iteration.Proposal (integer)

inductive Reason where
  | base | unit (k : Axis) | display (k : Axis)
  | conflict (k : Axis) (prev : Option Form) (selected : Setting)
  | digits
  deriving Repr, Lean.ToExpr, DecidableEq

def displayName (k : Axis) := k.name ++ "Display"
def prelude := Options.resolve Service.duration ++ ["style"]
def localesOK (o : Object) : Bool :=
  peek o "localeMatcher" == Value.undef && peek o "numberingSystem" == Value.undef

def choose {α : Type} (name : α → String) (xs : List α) (x : Text) : Option α :=
  xs.find? (fun k => decide (ascii (name k) = x))

def readAs {α : Type} (name : α → String) (xs : List α) (bad : Reason) :
    Value → Option (Except Reason (Option α))
  | .primitive .undef => some (.ok none)
  | .primitive (.text s) =>
    match choose name xs s with
    | some x => some (.ok (some x))
    | none => some (.error bad)
  | _ => none

def main (o : Object) : Option (Except Reason Form) := do
  match ← readAs Form.name styles .base (peek o "style") with
  | .error e => return .error e
  | .ok f => return .ok (f.getD .short)

def digits (o : Object) : Option (Except Reason (Option Nat)) := do
  match peek o "fractionalDigits" with
  | .primitive .undef => return .ok none
  | .primitive (.number x) =>
    let z ← integer (.number x)
    if 0 ≤ z ∧ z ≤ 9 then return .ok (some z.toNat)
    else return .error .digits
  | _ => none

structure UnitReply where
  reads : List String
  value : Except Reason Setting

def resolveUnit (o : Object) (two : Bool) (base : Form) (prev : Option Form)
    (k : Axis) : Option UnitReply := do
  let selected ← readAs Form.name (options k) (.unit k) (peek o k.name)
  let .ok f := selected | return ⟨[k.name],.error (.unit k)⟩
  let pair := [k.name,displayName k]
  let shown ← readAs Display.name [.auto,.always] (.display k) (peek o (displayName k))
  let .ok display := shown | return ⟨pair,.error (.display k)⟩
  let some r := get two base prev k f display |
    return ⟨pair,.error (.conflict k prev (prepare base prev k f display))⟩
  return ⟨pair,.ok r⟩

def previous (k : Axis) (r : Setting) (prev : Option Form) :=
  if continued k then some r.style else prev

structure Slots where
  base : Form
  pairs : List (Axis × Setting)
  fraction : Option Nat
  deriving Repr, Lean.ToExpr, DecidableEq

structure Answer where
  reads : List String
  result : Except Reason Slots

def Answer.prefixing (xs : List String) (a : Answer) : Answer :=
  ⟨xs ++ a.reads,a.result⟩

def Answer.prepend (k : Axis) (r : Setting) (xs : List String) (a : Answer) : Answer :=
  ⟨xs ++ a.reads,a.result.map (fun s => {s with pairs:=(k,r)::s.pairs})⟩

def last (o : Object) (base : Form) : Option Answer := do
  return ⟨["fractionalDigits"],(← digits o).map (fun frac => ⟨base,[],frac⟩)⟩

def scan (o : Object) (two : Bool) (base : Form) : Option Form → List Axis → Option Answer
  | _,[] => last o base
  | prev,k::ks => do
    let stage ← resolveUnit o two base prev k
    match stage.value with
    | .error bad => return ⟨stage.reads,.error bad⟩
    | .ok r =>
      let tail ← scan o two base (previous k r prev) ks
      return tail.prepend k r stage.reads

def resolve (o : Object) (two : Bool) : Option Answer := do
  guard (localesOK o)
  match ← main o with
  | .error reason => return ⟨prelude,.error reason⟩
  | .ok f => return (← scan o two f none ordered).prefixing prelude

end JsProof.Objects.Intl.Duration.Styles
