import Test262StringBracedScript

/-! Each line either contributes exactly one assertion or a piece of
the right-hand concatenation. Blank lines cannot terminate an open
expression. A completed call must have a closing delimiter and semicolon. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringBraced
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open Objects.Compound.Power (Engine Inputs ExactAt)
open Assign (indexKey lengthKey)
open StringPointBulk (initial Names installed mathId powId)

inductive Item where
  | trivia
  | execute (cmd : Command)
  | start (left : Form)
  | plus (piece : Term)
  | finish (piece : Term)
  deriving Repr, Lean.ToExpr

abbrev Program := List Item

def strip : List Char → List Char
  | ' ' :: cs | '\t' :: cs => strip cs
  | cs => cs

def statement (cs : List Char) : Option Item := do
  if cs.isEmpty then return .trivia
  if let some bad := malformed cs then return .execute (.syntaxError bad)
  if let some source := eat "assert.sameValue(" cs then
    let (actual,',' :: rest) ← field source | none
    let tail := strip rest
    if tail.isEmpty then return .start actual
    let (term,[')',';']) ← pieceOf tail | none
    return .execute (.same actual [term])
  else
    let (piece,rest) ← pieceOf cs
    match strip rest with
    | ['+'] => some (.plus piece)
    | [')',';'] => some (.finish piece)
    | _ => none

def line (s : String) : Option Item := do
  let cs := bytes s
  guard (!cs.contains '\n')
  statement (strip cs)

def chunks (s : String) : Option (Array (String × Item)) := do
  let mut out := #[]
  for row in s.splitOn "\n" do
    out := out.push (row,← line row)
  return out

def assemble (rev : List Command) (partialRow : Option (Form × List Term)) :
    Program → Option (List Command)
  | [] => if rev.isEmpty || partialRow.isSome then none else some rev.reverse
  | .trivia :: rest => assemble rev partialRow rest
  | .execute c :: rest => if partialRow.isSome then none else assemble (c :: rev) none rest
  | .start left :: rest => if partialRow.isSome then none else assemble rev (some (left,[])) rest
  | .plus piece :: rest => do
    let (x,prior) ← partialRow
    assemble rev (some (x,piece::prior)) rest
  | .finish piece :: rest => do
    let (x,prior) ← partialRow
    assemble (.same x (piece::prior).reverse :: rev) none rest

def produced := assemble [] none

def check (items : Program) := (produced items).any all

def Verified (items : Program) : Prop :=
  ∃ steps, produced items = some steps ∧
    ∀ engine, ExactAt engine 2 24 → Executed engine steps ∧ Calls (steps.flatMap trace)

theorem verified (ok : check items = true) : Verified items := by
  unfold check at ok
  cases hit : produced items with
  | none => rw [hit] at ok; cases ok
  | some cs =>
    rw [hit] at ok
    exact ⟨cs,hit,fun _ => executed ok⟩

end JsProof.Test262.StringBraced
