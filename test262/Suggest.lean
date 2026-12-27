import Test262Positive
import Test262Methods
import Test262Class
import Test262ClassProperties
import Test262Globals
import Test262Constants
import Test262Constructors
import Test262DirectConstructors
import TestNegativeStrings
import TestNegativeRegExp
import TestNegativeImports
import TestNegativeBindings
import TestNegativeClasses
import TestNegativeScopes
import TestNegativeModules
import TestNegativeResources
import TestNegativeLexical
import TestNegativeControl
import TestNegativeRaw
import TestNegativeFunctions
import TestNegativeIterations
import TestNegativeUnicodeSets
import TestNegativeBlocks
import Test262Runtime
import Test262Module
import Test262BindingCorrect
import Test262Assign
import Test262AssignProxy
import Test262AssignArray
import Test262Async
import Test262AsyncGen
import Test262Super
import Test262Copy
import Test262AsyncBinding
import Test262Spread
import Test262IsArray
import Test262AsyncClose
import Test262Array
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
  return !ss.isEmpty && Properties.check (Properties.familyWithGlobals ss) ss

private def constants (body : String) : Bool := Id.run do
  let .ok ts := Source.lexAll body | return false
  let some ss := Constants.parse ts | return false
  return !ss.isEmpty && Constants.check ss

private def classes (body : String) : Bool := Id.run do
  let .ok ts := Classes.lexAll body | return false
  let some p := Classes.parse ts | return false
  return !p.statements.isEmpty && p.check

private def classProperties (body : String) : Bool := Id.run do
  let .ok ts := Classes.lexAll body | return false
  let some p := Classes.WithProperties.parse ts | return false
  return !p.statements.isEmpty && p.check

private def asyncGen (body : String) : Bool := Id.run do
  let .ok ts := AsyncGen.lexAll body | return false
  let some p := AsyncGen.parse ts | return false
  return p.check

private def asyncClose (body : String) : Bool := Id.run do
  let .ok ts := AsyncClose.lexAll body | return false
  let some p := AsyncClose.parse ts | return false
  return p.check

private def superCall (variant : SuperScripts.Profile) (body : String) : Bool := Id.run do
  let .ok ts := SuperScripts.lexAll variant body | return false
  let some p := SuperScripts.parse variant ts | return false
  return SuperScripts.check variant p

private def copies (variant : CopyScripts.Profile) (body : String) : Bool := Id.run do
  let .ok ts := CopyScripts.lexAll body | return false
  let some p := CopyScripts.parse ts | return false
  return CopyScripts.check variant p

private def spread (body : String) : Bool := Id.run do
  let .ok ts := SpreadScripts.lexAll body | return false
  let some ss := SpreadScripts.parse ts | return false
  return !ss.isEmpty && SpreadScripts.check ss

private def arrays (body : String) : Bool := Id.run do
  let .ok ts := ArrayScripts.lexAll body | return false
  let some ss := ArrayScripts.parse ts | return false
  return !ss.isEmpty && ArrayScripts.check ss

private def isArray (body : String) : Bool := Id.run do
  let .ok ts := IsArrayScripts.lexAll body | return false
  let some ss := IsArrayScripts.parse ts | return false
  return !ss.isEmpty && IsArrayScripts.check ss

private def asynchronous (body : String) : Bool := Id.run do
  let .ok ts := Async.lexAll body | return false
  let some p := Async.parse ts | return false
  return p.check

private def assigns (compare : Bool) (body : String) : Bool := Id.run do
  let .ok ts := Assignments.lexAll body | return false
  let some ss := Assignments.parse ts | return false
  return Assignments.check compare ss

private def asyncBinding (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := AsyncBinding.lexAll body | return false
  let some p := AsyncBinding.parse ts | return false
  return p.check helper

private def binding (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := Destructuring.lexAll body | return false
  let some p := Destructuring.parse ts | return false
  return p.check helper

private def arrayAssign (body : String) : Bool := Id.run do
  let .ok ts := ArrayAssignments.lexAll body | return false
  let some ss := ArrayAssignments.parse ts | return false
  return ArrayAssignments.check ss

private def proxy (compare : Bool) (body : String) : Bool := Id.run do
  let .ok ts := ProxyAssignments.lexAll body | return false
  let some ss := ProxyAssignments.parse ts | return false
  return ProxyAssignments.check compare ss

private def direct (body : String) : Bool := Id.run do
  let .ok ts := Arrow.lexAll body | return false
  let some ss := DirectConstructors.parse ts | return false
  return !ss.isEmpty && DirectConstructors.check Properties.standard ss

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
  else if Negative.RegExp.rejects strict raw then some "regexp"
  else if Negative.Imports.rejects strict raw then some "imports"
  else if Negative.Bindings.rejects strict raw then some "bindings"
  else if Negative.Classes.rejects strict raw then some "classErrors"
  else if Negative.Scopes.rejects strict raw then some "scopes"
  else if Negative.ResourceErrors.rejects strict raw then some "resourceErrors"
  else if Negative.LexicalErrors.rejects strict raw then some "lexicalErrors"
  else if Negative.FunctionErrors.rejects strict raw then some "functions"
  else if Negative.ControlErrors.rejects strict raw then some "control"
  else if Negative.IterationErrors.rejects strict raw then some "iterations"
  else if Negative.UnicodeSets.rejects strict raw then some "unicodeSets"
  else if Negative.BlockErrors.rejects strict raw then some "blocks"
  else none

private def runtime (metadata source : String) : Bool := Id.run do
  let name :: modes := metadata.splitOn "/" | return false
  let some e := Runtime.errorName name | return false
  return !modes.isEmpty && modes.all (fun mode => match mode with
    | "sloppy" => Runtime.check .sloppy source e
    | "strict" => Runtime.check .strict source e
    | "raw" => Runtime.check .raw source e
    | _ => false)

private def graph (kind name body : String) : Bool := Id.run do
  let .ok (.arr entries) := Lean.Json.parse body | return false
  let mut files : Array Modules.File := #[]
  for pair in entries do
    let .arr #[.str path, .str source] := pair | return false
    files := files.push ⟨path, source⟩
  if kind = "resolution" then
    return name == "SyntaxError" && Modules.checkGraph files.toList .resolution
  let some e := Runtime.errorName name | return false
  return Modules.checkGraph files.toList (.runtime e)

private def candidate (kind header body : String) : Option String :=
  match kind with
  | "resolution" | "moduleRuntime" => if graph kind header body then some kind else none
  | "rawErrors" => if Negative.RawErrors.rejects body then some kind else none
  | "moduleErrors" => if Negative.ModuleErrors.rejects (header ++ body) then some kind else none
  | "runtime" => if runtime header body then some kind else none
  | "sloppy" => negative false (header ++ body)
  | "strict" => negative true (header ++ body)
  | "positive" => if headerOK header && positive body then some kind else none
  | "binding" | "bindingCompare" | "bindingProperties" =>
    if headerOK header && binding (kind == "bindingProperties") body then some kind else none
  | "superItems" =>
    if !headerOK header then none
    else if superCall .items body then some kind
    else if superCall (.record .plain) body then some "superCopy"
    else none
  | "superCompare" | "superProperty" =>
    let profile := if kind == "superCompare" then CopyScripts.Profile.compare else .properties
    if headerOK header && superCall (.record profile) body then some kind else none
  | "copy" | "copyProperty" | "copyCompare" =>
    let profile := if kind == "copy" then CopyScripts.Profile.plain
      else if kind == "copyProperty" then .properties else .compare
    if !headerOK header then none
    else if copies profile body then some kind
    else if kind == "copy" && spread body then some "spread"
    else none
  | "spread" => if headerOK header && spread body then some kind else none
  | "arrayScript" =>
    if !headerOK header then none
    else if arrays body then some kind
    else if isArray body then some "isArrayScript"
    else if positive body then some "positive"
    else none
  | "asyncBindingCompare" | "asyncBindingProperties" =>
    if headerOK header && asyncBinding (kind == "asyncBindingProperties") body then some kind else none
  | "async" =>
    if !headerOK header then none
    else if asynchronous body then some kind
    else if asyncGen body then some "asyncGen"
    else if asyncClose body then some "asyncClose"
    else if asyncBinding false body then some "asyncBinding"
    else none
  | "assign" =>
    if !headerOK header then none
    else if assigns false body then some kind
    else if proxy false body then some "assignProxy"
    else if arrayAssign body then some "assignArray"
    else none
  | "assignCompare" =>
    if !headerOK header then none
    else if assigns true body then some kind
    else if proxy true body then some "assignProxyCompare"
    else none
  | "classes" => if headerOK header && classes body then some kind else none
  | "directConstructors" => if headerOK header && direct body then some kind else none
  | "constructors" => if headerOK header && constructors body then some kind else none
  | "properties" =>
    if !headerOK header then none
    else if properties body then some kind
    else if constants body then some "constants"
    else if classProperties body then some "classProperties"
    else none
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
