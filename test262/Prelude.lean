import Test262Reflexivity
import Test262Positive
import TestNegativeControls
import TestNegativeStrict
import TestNegativeTargetsStrict
import TestNegativeNames
import TestNegativeNumerics
import Test262Methods
import Test262Globals
import Test262Constants
import Test262Class
import Test262ClassProperties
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
import Test262WriteCorrect
import Test262Assign
import Test262AssignProxy
import Test262AssignArray
import Test262Async
import Test262AsyncGen
import Test262PromiseMethod
import Test262SearchEffects
import Test262ClassElements
import Test262ArraySearch
import Test262AsyncForBinding
import Test262Literal
import Test262Computed
import Test262Super
import Test262Copy
import Test262AsyncBinding
import Test262Spread
import Test262IsArray
import Test262AsyncClose
import Test262Array
import Lean.Elab.Term

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

-- Proposal only. A separate kernel equality is required for each stage.
elab "snapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Lex.lexAll body | throwError "unsupported token"
  let some ss := Positive.parse ts | throwError "unsupported statement"
  return Lean.toExpr (ts, ss)

-- This proposal crosses the same independent kernel checks as the
-- ordinary positive assertion fragment.
elab "propertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Source.lexAll body | throwError "unsupported token"
  let some ss := Properties.parse ts | throwError "unsupported descriptor assertion"
  return Lean.toExpr (ts, ss)

elab "constructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Arrow.lexAll body | throwError "unsupported token"
  let some ss := Constructors.parse ts | throwError "unsupported constructor assertion"
  return Lean.toExpr (ts, ss)

elab "classSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.lexAll body | throwError "unsupported class token"
  let some p := Classes.parse ts | throwError "unsupported class script"
  return Lean.toExpr (ts, p)

elab "constantSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Source.lexAll body | throwError "unsupported token"
  let some ss := Constants.parse ts | throwError "unsupported constant descriptor assertion"
  return Lean.toExpr (ts, ss)

elab "classPropertySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.lexAll body | throwError "unsupported class token"
  let some p := Classes.WithProperties.parse ts | throwError "unsupported class script"
  return Lean.toExpr (ts, p)

elab "assignSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Assignments.lexAll body | throwError "unsupported token"
  let some ss := Assignments.parse ts | throwError "unsupported assignment program"
  return Lean.toExpr (ts, ss)

elab "asyncSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Async.lexAll body | throwError "unsupported async token"
  let some p := Async.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "assignArraySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some stripped := Assignments.stripComments body | throwError "invalid comment"
  let some rewritten := Arrow.prepare stripped | throwError "invalid arrow"
  let .ok ts := ArrayAssignments.lexAll body | throwError "unsupported token"
  let some ss := ArrayAssignments.parse ts | throwError "unsupported assignment program"
  return Lean.toExpr (stripped, rewritten, ts, ss)

elab "assignProxySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ProxyAssignments.lexAll body | throwError "unsupported token"
  let some ss := ProxyAssignments.parse ts | throwError "unsupported assignment program"
  return Lean.toExpr (ts, ss)

elab "directConstructorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Arrow.lexAll body | throwError "unsupported token"
  let some ss := DirectConstructors.parse ts | throwError "unsupported direct constructor script"
  return Lean.toExpr (ts, ss)

elab "asyncBindingSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncBinding.lexAll body | throwError "unsupported async token"
  let some p := AsyncBinding.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncForBindingSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncForBinding.lexAll body | throwError "unsupported async token"
  let some p := AsyncForBinding.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "promiseMethodSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := PromiseMethod.lexAll body | throwError "unsupported Promise method token"
  let some p := PromiseMethod.parse ts | throwError "unsupported Promise method script"
  return Lean.toExpr (ts, p)

elab "asyncGenSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncGen.lexAll body | throwError "unsupported async token"
  let some p := AsyncGen.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "arrayScriptSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ArrayScripts.lexAll body | throwError "unsupported token"
  let some ss := ArrayScripts.parse ts | throwError "unsupported array program"
  return Lean.toExpr (ts, ss)

elab "asyncCloseSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncClose.lexAll body | throwError "unsupported async token"
  let some p := AsyncClose.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "isArrayScriptSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := IsArrayScripts.lexAll body | throwError "unsupported token"
  let some ss := IsArrayScripts.parse ts | throwError "unsupported array program"
  return Lean.toExpr (ts, ss)

elab "writeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Destructuring.Write.lexAll body | throwError "unsupported target token"
  let some p := Destructuring.Write.parse ts | throwError "unsupported assignment pattern"
  return Lean.toExpr (ts,p)

elab "bindingSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Destructuring.lexAll body | throwError "unsupported binding token"
  let some p := Destructuring.parse ts | throwError "unsupported binding script"
  return Lean.toExpr (ts, p)

elab "spreadSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SpreadScripts.lexAll body | throwError "unsupported token"
  let some ss := SpreadScripts.parse ts | throwError "unsupported spread program"
  return Lean.toExpr (ts, ss)

elab "copySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CopyScripts.lexAll body | throwError "unsupported token"
  let some ss := CopyScripts.parse ts | throwError "unsupported object spread program"
  return Lean.toExpr (ts, ss)

elab "superSnapshot%" mode:str filename:str : term => do
  let profile : SuperScripts.Profile ← match mode.getString with
    | "SuperItems" => pure .items
    | "SuperCopy" => pure (.record .plain)
    | "SuperProperty" => pure (.record .properties)
    | "SuperCompare" => pure (.record .compare)
    | _ => throwError "unsupported super profile"
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SuperScripts.lexAll profile body | throwError "unsupported token"
  let some ss := SuperScripts.parse profile ts | throwError "unsupported super call"
  return Lean.toExpr (ts, ss)

elab "classComputedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.WithComputed.lexAll body | throwError "unsupported computed-name token"
  let some p := Classes.WithComputed.parse ts | throwError "unsupported computed-name script"
  return Lean.toExpr (ts,p)

elab "literalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := LiteralScripts.lexAll body | throwError "unsupported token"
  let some ss := LiteralScripts.parse ts | throwError "unsupported nested literal program"
  return Lean.toExpr (ts, ss)

elab "classElementsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.Elements.lexAll body | throwError "unsupported class-element token"
  let some p := Classes.Elements.parse ts | throwError "unsupported class-element script"
  return Lean.toExpr (ts,p)

deriving instance Lean.ToExpr for JsProof.Test262.Lex.Slot

-- Each proposed intermediate string and token stream has its own
-- kernel equality, including comment erasure and arrow rewriting.
structure SearchTrace (α : Type) where
  normalized : String
  masked : String × List Lex.Slot
  stripped : String
  rewritten : String
  plain : JsProof.Values.Source.Tokens
  tokens : Lex.Tokens
  statements : List α
  deriving Lean.ToExpr

def proposeSearch {α : Type} (source : String) (parse : Lex.Tokens → Option (List α)) :
    Option (SearchTrace α) := do
  let .ok masked := Lex.prepare source | none
  let stripped ← Assignments.stripComments masked.1
  let rewritten ← Arrow.prepare stripped
  let .ok raw := Assignments.lexAll masked.1 | none
  let .ok ts := Lex.restore masked.2 raw | none
  let ss ← parse ts
  return ⟨source, masked, stripped, rewritten, raw, ts, ss⟩

elab "searchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some trace := proposeSearch body SearchScripts.parse | throwError "unsupported array search"
  return Lean.toExpr trace

elab "searchEffectsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok source := SearchEffects.prepare body | throwError "invalid update or comment"
  let some trace := proposeSearch source SearchEffects.parse | throwError "unsupported search effects"
  return Lean.toExpr trace

def echoGraph (files : List Modules.File) : IO Unit := do
  let data := files.toArray.map fun f => Lean.Json.arr #[.str f.name, .str f.source]
  IO.println ("source " ++ (Lean.Json.arr data).compress)

def echo (source : String) : IO Unit :=
  IO.println ("source " ++ (Lean.Json.str source).compress)
