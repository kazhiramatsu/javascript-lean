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
import TestNegativeStrict
import TestNegativeTargetsStrict
import TestNegativeNames
import TestNegativeNumerics

/-! Discovery order for syntax errors, shared with compound tags. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values
namespace JsProof.Discovery

-- Both grammars reject a bare call on the left of a logical assignment.
-- Prefer the target-specific derivation in that intersection. A declaration
-- before the call still needs the complete statement grammar.
def negative (strict : Bool) (raw : String) : Option String :=
  if Negative.rejects strict raw then
    match Negative.Targets.inspect strict raw with
    | some (use, .call) =>
      if Negative.Targets.invalid strict use .call then some "assignment" else some "parse"
    | _ => some "parse"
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

def errors (kind header body : String) : Option String :=
  match kind with
  | "rawErrors" => if Negative.RawErrors.rejects body then some kind else none
  | "moduleErrors" => if Negative.ModuleErrors.rejects (header ++ body) then some kind else none
  | "sloppy" => negative false (header ++ body)
  | "strict" => negative true (header ++ body)
  | _ => none

end JsProof.Discovery
