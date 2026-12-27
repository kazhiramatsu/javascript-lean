import ObjectStringForm
import Test262StringPosition

/-! Bind the five algorithms to the standard String table. The
declaration of a string or method alias may end at a line break before assert.
The remainder uses the closed String Scripts scope and argument
reader, including counters and explicit receivers. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringForm
open Objects.Strings

def resolve : String → Option Form
  | "trimStart" => some (.trim .start)
  | "trimEnd" => some (.trim .finish)
  | "trim" => some (.trim .both)
  | "isWellFormed" => some .isWellFormed
  | "toWellFormed" => some .toWellFormed
  | _ => none

def library : StringScripts.Library Form where
  resolve := resolve
  name := Form.name
  arity := fun _ => 0
  plan := Form.plan

theorem specified : library.Specified := by
  intro m
  cases m with
  | trim side =>
    cases side with
    | start => exact StringPosition.listed 13 rfl
    | finish => exact StringPosition.listed 12 rfl
    | both => exact StringPosition.listed 11 rfl
  | isWellFormed => exact StringPosition.listed 3 rfl
  | toWellFormed => exact StringPosition.listed 10 rfl

def kinds (closed : Bool) : Lex.Tokens → TypedArrayBrands.Tokens
  | [] => []
  | t :: ts =>
    let ends := match t.kind with
      | .rp | .rc | .text _ => true
      | .word id => (resolve id).isSome
      | _ => false
    let starts := match t.kind with | .word "assert" => true | _ => false
    let rest := t.kind :: kinds ends ts
    if closed && t.line && starts then .semi :: rest else rest

abbrev lexAll := DataViewNumericScan.lexAll
abbrev Program := StringScripts.Program
def parse (ts : Lex.Tokens) :=
  StringScripts.Parser.statements library ts.length {} (kinds false ts)
def check := StringScripts.check library
def Verified := StringScripts.Verified library

theorem verified (ok : check p = true) : Verified p := StringScripts.verified specified ok

end JsProof.Test262.StringForm
