import Test262Positive
import Test262Methods
import Test262Constructors
import TestNegativeStrings
import TestNegativeStrict
import TestNegativeTargetsStrict
import TestNegativeNames
import TestNegativeNumerics
import Lean.Data.Json

/- Fast candidate discovery only. The proof run separately rechecks every
source, intermediate result and proposition in the kernel. -/
open JsProof.Test262 JsProof.Values

private def positive (body : String) : Bool := Id.run do
  let .ok ts := Lex.lexAll body | return false
  let some ss := Positive.parse ts | return false
  return !ss.isEmpty && ss.all Positive.Statement.check

private def properties (body : String) : Bool := Id.run do
  let .ok ts := Source.lexAll body | return false
  let some ss := Properties.parse ts | return false
  return !ss.isEmpty && Properties.check (Properties.family ss) ss

private def constructors (body : String) : Bool := Id.run do
  let .ok ts := Arrow.lexAll body | return false
  let some ss := Constructors.parse ts | return false
  return Constructors.check Properties.standard ss

-- A sloppy rejection also handles the prefixed variant via the respective
-- strictness theorem. For strict-only cases the directive is mandatory.
private def negative (strict : Bool) (raw : String) : Option String :=
  if Negative.rejects strict raw then some "parse"
  else if Negative.Targets.rejects strict raw then some "assignment"
  else if Negative.Names.rejects strict raw then some "names"
  else if Negative.Numerics.rejects strict raw then some "numerics"
  else if Negative.Strings.rejects strict raw then some "strings"
  else none

private def candidate (kind header body : String) : Option String :=
  match kind with
  | "sloppy" => negative false (header ++ body)
  | "strict" => negative true (header ++ body)
  | "positive" => if headerOK header && positive body then some kind else none
  | "constructors" => if headerOK header && constructors body then some kind else none
  | "properties" => if headerOK header && properties body then some kind else none
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := candidate kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
