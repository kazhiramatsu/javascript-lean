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
import Test262YieldCorrect
import Test262LoopExit
import Test262Assign
import Test262AssignProxy
import Test262AssignArray
import Test262Async
import Test262AsyncGen
import Test262AsyncParamThrow
import Test262AsyncParams
import Test262ComputedYield
import Test262ComputedDecimal
import Test262ClassPrivateEval
import Test262JoinSplit
import Test262ClassFactory
import Test262AsyncReject
import Test262ConcatSplit
import Test262ClassEval
import Test262AsyncDelegate
import Test262ClassFresh
import Test262RangeSplit
import Test262ArrayFuel
import Test262ClassStamp
import Test262AsyncLet
import Test262AsyncHead
import Test262AsyncNull
import Test262Defaults
import Test262EditSplit
import Test262AsyncTicks
import Test262PrivateScope
import Test262AsyncForYield
import Test262PrivateGenerator
import Test262Inherited
import Test262AsyncForWritePromise
import Test262Field
import Test262CallbackBranch
import Test262Callback
import Test262Heritage
import Test262PromiseMethod
import Test262SearchEffects
import Test262ClassElements
import Test262ArraySearch
import Test262Descriptor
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

elab "heritageSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Heritage.lexAll body | throwError "unsupported heritage token"
  let some p := Heritage.parse ts | throwError "unsupported heritage script"
  return Lean.toExpr (ts,p)

elab "callbackSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CallbackScripts.lexAll body | throwError "unsupported token"
  let some ss := CallbackScripts.parse ts | throwError "unsupported array callback program"
  return Lean.toExpr (ts, ss)

elab "branchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BranchScripts.lexAll body | throwError "unsupported token"
  let some ss := BranchScripts.parse ts | throwError "unsupported conditional array callback program"
  return Lean.toExpr (ts, ss)

elab "fieldPropertiesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.Fields.lexAll body | throwError "unsupported fieldProperties token"
  let some p := Classes.Fields.parse ts | throwError "unsupported fieldProperties script"
  return Lean.toExpr (ts,p)

elab "asyncForWriteSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncForWrite.lexAll body | throwError "unsupported async token"
  let some p := AsyncForWrite.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "inheritedSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := InheritedScripts.lexAll body | throwError "unsupported token"
  let some ss := InheritedScripts.parse ts | throwError "unsupported inherited callback program"
  return Lean.toExpr (ts, ss)

elab "yieldSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Destructuring.Write.lexAll body | throwError "unsupported generator token"
  let some task := Destructuring.Yielding.parse ts | throwError "unsupported generator program"
  return Lean.toExpr (ts,task)

elab "loopExitSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Destructuring.lexAll body | throwError "unsupported loop token"
  let some p := Destructuring.LoopExit.parse ts | throwError "unsupported loop return"
  return Lean.toExpr (ts,p)

elab "privateGeneratorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.PrivateGenerator.lexAll body | throwError "unsupported privateGenerator token"
  let some p := Classes.PrivateGenerator.parse ts | throwError "unsupported privateGenerator script"
  return Lean.toExpr (ts,p)

elab "asyncForYieldSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncForYield.lexAll body | throwError "unsupported async token"
  let some p := AsyncForYield.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "privateScopeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.PrivateScope.lexAll body | throwError "unsupported privateScope token"
  let some p := Classes.PrivateScope.parse ts | throwError "unsupported privateScope script"
  return Lean.toExpr (ts,p)

elab "asyncTicksSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncTicks.lexAll body | throwError "unsupported async token"
  let some p := AsyncTicks.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "editSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := EditScripts.lexAll body | throwError "unsupported token"
  let some ss := EditScripts.parse ts | throwError "unsupported array edit program"
  let (a,b) := ArrayScan.chunks body
  let some mid := EditScripts.execute EditScripts.initial (EditScripts.before ss)
    | throwError "unsupported array edit prefix"
  return Lean.toExpr (a,b,ArrayScan.first a,ArrayScan.second a b,ts,ss,mid,a.utf8ByteSize,b.utf8ByteSize)

elab "defaultsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Defaults.lexAll body | throwError "unsupported defaults token"
  let some p := Defaults.parse ts | throwError "unsupported defaults script"
  return Lean.toExpr (ts,p)

elab "asyncLetSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncLet.lexAll body | throwError "unsupported async token"
  let some p := AsyncLet.parse false ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncHeadSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncHead.lexAll body | throwError "unsupported async token"
  let some p := AsyncHead.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncNullSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncNull.lexAll body | throwError "unsupported async token"
  let some p := AsyncNull.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "classStampSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.Stamp.lexAll body | throwError "unsupported classStamp token"
  let some p := Classes.Stamp.parse ts | throwError "unsupported classStamp script"
  return Lean.toExpr (ts,p)

elab "rangeSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := RangeScripts.lexAll body | throwError "unsupported token"
  let some ss := RangeScripts.parse ts | throwError "unsupported array range program"
  let (a,b) := ArrayScan.chunks body
  let some mid := RangeScripts.execute RangeScripts.initial (RangeScripts.before ss)
    | throwError "unsupported array range prefix"
  return Lean.toExpr (a,b,ArrayScan.first a,ArrayScan.second a b,ts,ss,mid,a.utf8ByteSize,b.utf8ByteSize)

elab "classFreshSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.Fresh.lexAll body | throwError "unsupported classFresh token"
  let some p := Classes.Fresh.parse ts | throwError "unsupported classFresh script"
  return Lean.toExpr (ts,p)

elab "descriptorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some trace := proposeSearch body DescriptorScripts.parse | throwError "unsupported descriptor script"
  return Lean.toExpr trace

elab "asyncDelegateSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncDelegate.lexAll body | throwError "unsupported async token"
  let some p := AsyncDelegate.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "classEvalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.FieldEval.lexAll body | throwError "unsupported classEval token"
  let some p := Classes.FieldEval.parse ts | throwError "unsupported classEval script"
  return Lean.toExpr (ts,p)

elab "concatSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := ConcatScripts.lexAll body | throwError "unsupported token"
  let some ss := ConcatScripts.parse ts | throwError "unsupported array concat program"
  let (a,b) := ArrayScan.chunks body
  let some mid := ConcatScripts.execute ConcatScripts.initial (ConcatScripts.before ss)
    | throwError "unsupported array concat prefix"
  return Lean.toExpr (a,b,ArrayLines.first a,ArrayLines.second a b,ts,ss,mid,a.utf8ByteSize,b.utf8ByteSize)

elab "asyncRejectSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncReject.lexAll body | throwError "unsupported async token"
  let some p := AsyncReject.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "classFactorySnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.Factory.lexAll body | throwError "unsupported classFactory token"
  let some p := Classes.Factory.parse ts | throwError "unsupported classFactory script"
  return Lean.toExpr (ts,p)

elab "joinSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := JoinScripts.lexAll body | throwError "unsupported token"
  let some ss := JoinScripts.parse ts | throwError "unsupported array join program"
  let (a,b) := ArrayScan.chunks body
  let some mid := JoinScripts.execute JoinScripts.initial (JoinScripts.before ss)
    | throwError "unsupported array join prefix"
  return Lean.toExpr (a,b,ArrayLines.first a,ArrayLines.second a b,ts,ss,mid,a.utf8ByteSize,b.utf8ByteSize)

elab "classPrivateEvalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.PrivateEval.lexAll body | throwError "unsupported classPrivateEval token"
  let some p := Classes.PrivateEval.parse ts | throwError "unsupported classPrivateEval script"
  return Lean.toExpr (ts,p)

elab "computedDecimalSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.DecimalKeys.lexAll body | throwError "unsupported computedDecimal token"
  let some p := Classes.DecimalKeys.parse ts | throwError "unsupported computedDecimal script"
  return Lean.toExpr (ts,p)

elab "computedYieldSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := Classes.YieldKeys.lexAll body | throwError "unsupported computedYield token"
  let some p := Classes.YieldKeys.parse ts | throwError "unsupported computedYield script"
  return Lean.toExpr (ts,p)

elab "asyncParamsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncParams.lexAll body | throwError "unsupported async token"
  let some p := AsyncParams.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

elab "asyncParamThrowSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := AsyncParamThrow.lexAll body | throwError "unsupported async token"
  let some p := AsyncParamThrow.parse ts | throwError "unsupported async script"
  return Lean.toExpr (ts, p)

def echoGraph (files : List Modules.File) : IO Unit := do
  let data := files.toArray.map fun f => Lean.Json.arr #[.str f.name, .str f.source]
  IO.println ("source " ++ (Lean.Json.arr data).compress)

def echo (source : String) : IO Unit :=
  IO.println ("source " ++ (Lean.Json.str source).compress)
