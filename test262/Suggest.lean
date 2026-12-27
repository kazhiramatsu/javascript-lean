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
import Test262ModuleLocal
import Test262TlaPass
import Test262ModuleAsync
import Test262ModuleJobs
import Test262ModuleTree
import Test262ModuleDynamic
import Test262ModuleThen
import Test262LiveRun
import Test262ModuleGlobalPass
import Test262ModuleNamespacePass
import Test262ModuleMetaPass
import Test262ModuleNamesPass
import Test262BindingCorrect
import Test262WriteCorrect
import Test262YieldCorrect
import Test262LoopExit
import Test262Assign
import Test262AssignProxy
import Test262AssignArray
import Test262Async
import Test262AsyncGen
import Test262PromiseTail
import Test262Enumerate
import Test262TypedArrayUpdate
import Test262PromiseIdentity
import Test262TypedArrayDirectWrite
import Test262IntrinsicVerify
import Test262PromiseFollow
import Test262TypedArrayIndexRealm
import Test262IntrinsicType
import Test262PromiseBirth
import Test262TypedArrayDelete
import Test262IntrinsicIntegrity
import Test262PromiseSurface
import Test262TypedArrayOrdinary
import Test262IntrinsicOwn
import Test262OwnCheck
import Test262PromiseLift
import Test262TypedArrayIndex
import Test262WithScopeTail
import Test262PromiseFlow
import Test262WithScope
import Test262TypedArrayConversion
import Test262DataViewConversion
import Test262ProxyWith
import Test262PromiseBarrier
import Test262ProxyPrototype
import Test262DataViewPrimitive
import Test262PromiseCallable
import Test262PromiseExecutor
import Test262ProxyCall
import Test262DataViewShared
import Test262DataViewAccess
import Test262DataViewHelpers
import Test262ProxyCreate
import Test262DataViewDirect
import Test262PromiseStatic
import Test262ProxyEffects
import Test262DataViewConstruct
import Test262PromiseTry
import Test262ProxyOrigin
import Test262AsyncPromiseTry
import Test262DataViewResize
import Test262FunctionOrigin
import Test262TypedArrayResize
import Test262AsyncPromiseMixed
import Test262ProtoRealm
import Test262TypedArrayDetach
import Test262AsyncPromiseCapability
import Test262ThrowType
import Test262ErrorFamily
import Test262AsyncPromiseFinally
import Test262DataViewBytes
import Test262AsyncPromisePrototype
import Test262GeneratorMeta
import Test262DataViewDetach
import Test262DataViewRange
import Test262DataViewBrand
import Test262TypedArrayConcrete
import Test262AsyncPromiseInputs
import Test262AsyncPromiseReaction
import Test262GeneratorControl
import Test262YieldSpread
import Test262YieldDelegate
import Test262AsyncPromiseResolve
import Test262TypedArrayInheritance
import Test262TypedArrayConstructor
import Test262TypedArrayProperty
import Test262TypedArrayBrand
import Test262GeneratorMethod
import Test262AsyncPromiseOrder
import Test262SpeciesCapture
import Test262ObjectLiteral
import Test262AsyncThenable
import Test262SpeciesProbe
import Test262ClassBindings
import Test262SpeciesEditProperty
import Test262AsyncPromiseDispatch
import Test262ScopeEval
import Test262SpeciesEdit
import Test262ParameterScope
import Test262AsyncPromiseInvoke
import Test262SpeciesProperty
import Test262ArgumentDefaults
import Test262AsyncPromiseIter
import Test262Species
import Test262FunctionMetadata
import Test262Setter
import Test262AsyncClassBare
import Test262AsyncClassAll
import Test262ObjectDefaults
import Test262Accessor
import Test262FunctionForbidden
import Test262ClassForbidden
import Test262Forward
import Test262ClassReturn
import Test262ArgumentCalls
import Test262AsyncElements
import Test262ClassGrammar
import Test262Frame
import Test262AsyncPatternThrow
import Test262ComputedAbrupt
import Test262SortSplit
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
import Test262Arguments
import Test262EvalErrors
import Test262ArgumentEscape
import Test262LegacyCaller
import Test262ArgumentContext
import Test262ArgumentProbe
import Test262Unmapped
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

private def fieldPropertiesCandidate (body : String) : Bool :=
  match Classes.Fields.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.Fields.parse ts with
    | some p => p.check
    | none => false

private def heritageCandidate (body : String) : Bool :=
  match Heritage.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Heritage.parse ts with
    | some p => p.check
    | none => false

private def functionOrigin (body : String) : Option String := do
  let .ok ts := FunctionOrigin.lexAll body | none
  let p ← FunctionOrigin.parse ts
  let n ← [1,2,3,4].find? p.check
  return "functionOrigin" ++ toString n

private def proxyOriginCandidate (hosts : Nat) (body : String) : Bool :=
  match ProxyOrigin.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ProxyOrigin.parse ts with
    | some p => p.check hosts
    | none => false

private def synchronousTry (body : String) : Bool := Id.run do
  let .ok ts := PromiseTry.lexAll body | return false
  let some p := PromiseTry.parse ts | return false
  return p.check

private def protoRealmCandidate (body : String) : Bool :=
  match ProtoRealm.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ProtoRealm.parse ts with
    | some p => p.check
    | none => false

private def classFactoryCandidate (realms : Bool) (body : String) : Bool :=
  match Classes.Factory.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.Factory.parse ts with
    | some p => p.check realms
    | none => false

private def classPrivateEvalCandidate (body : String) : Bool :=
  match Classes.PrivateEval.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.PrivateEval.parse ts with
    | some p => p.check
    | none => false

private def classEvalCandidate (mode body : String) : Bool := Id.run do
  let .ok ts := Classes.FieldEval.lexAll body | return false
  let some p := Classes.FieldEval.parse ts | return false
  match mode with
  | "both" => return p.check .both
  | "strict" => return p.check .strict
  | "sloppy" => return p.check .sloppy
  | _ => return false

private def classFreshCandidate (body : String) : Bool :=
  match Classes.Fresh.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.Fresh.parse ts with
    | some p => p.check
    | none => false

private def classStampCandidate (helpers : Bool) (body : String) : Bool :=
  match Classes.Stamp.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.Stamp.parse ts with
    | some p => p.check helpers
    | none => false

private def functionForbiddenCandidate (body : String) : Bool :=
  match FunctionRestricted.lexAll body with
  | .error _ => false
  | .ok ts =>
    match FunctionRestricted.parse ts with
    | some p => p.check
    | none => false

private def objectDefaultsCandidate (body : String) : Bool :=
  match ObjectDefaults.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ObjectDefaults.parse ts with
    | some p => p.check
    | none => false

private def classBindingsCandidate (body : String) : Bool :=
  match ClassBindings.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ClassBindings.parse ts with
    | some p => p.check
    | none => false

private def classForbiddenCandidate (body : String) : Bool :=
  match Classes.Restricted.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.Restricted.parse ts with
    | some p => p.check
    | none => false

private def classReturnCandidate (body : String) : Bool :=
  match Classes.Derived.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.Derived.parse ts with
    | some p => p.check
    | none => false

private def classGrammarCandidate (propertyHelper : Bool) (body : String) : Bool :=
  match Classes.Grammar.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.Grammar.parse ts with
    | some p => p.check propertyHelper
    | none => false

private def classElementsCandidate (body : String) : Bool :=
  match Classes.Elements.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.Elements.parse ts with
    | some p => !p.assertions.isEmpty && p.check
    | none => false

private def computedYieldCandidate (body : String) : Bool :=
  match Classes.YieldKeys.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.YieldKeys.parse ts with
    | some p => p.check
    | none => false

private def computedAbruptCandidate (body : String) : Bool :=
  match Classes.KeyAbrupt.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.KeyAbrupt.parse ts with
    | some p => p.check
    | none => false

private def computedDecimalCandidate (body : String) : Bool :=
  match Classes.DecimalKeys.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.DecimalKeys.parse ts with
    | some p => p.check
    | none => false

private def classComputedCandidate (body : String) : Bool :=
  match Classes.WithComputed.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.WithComputed.parse ts with
    | some p => !p.statements.isEmpty && p.check
    | none => false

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

private def asyncParams (body : String) : Bool := Id.run do
  let .ok ts := AsyncParams.lexAll body | return false
  let some p := AsyncParams.parse ts | return false
  return p.check

private def generatorPatternThrow (body : String) : Bool := Id.run do
  let .ok ts := AsyncPatternThrow.lexAll body | return false
  let some p := AsyncPatternThrow.parse ts | return false
  return p.check

private def generatorParamThrow (body : String) : Bool := Id.run do
  let .ok ts := AsyncParamThrow.lexAll body | return false
  let some p := AsyncParamThrow.parse ts | return false
  return p.check

private def asyncReject (body : String) : Bool := Id.run do
  let .ok ts := AsyncReject.lexAll body | return false
  let some p := AsyncReject.parse ts | return false
  return p.check

private def asyncDelegate (body : String) : Bool := Id.run do
  let .ok ts := AsyncDelegate.lexAll body | return false
  let some p := AsyncDelegate.parse ts | return false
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

private def arraySpeciesCapture (body : String) : Bool := Id.run do
  let .ok ts := SpeciesCaptures.lexAll body | return false
  let some p := SpeciesCaptures.parse ts | return false
  return SpeciesCaptures.check p

private def objectLiteralCandidate (helper : Bool) (body : String) : Bool :=
  match ObjectLiteral.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ObjectLiteral.parse ts with
    | some p => p.check helper
    | none => false

private def arraySpeciesEdit (body : String) : Option String := do
  let .ok ts := SpeciesEdits.lexAll body | none
  if let some ss := SpeciesEdits.parse false ts then
    guard (SpeciesEdits.check false ss)
    return "arraySpeciesEdit"
  let ss ← SpeciesEdits.parse true ts
  guard (SpeciesEdits.check true ss)
  return "arraySpeciesEditRealm"

private def arraySpeciesEditProperty (body : String) : Bool := Id.run do
  let .ok ts := SpeciesEditProperties.lexAll body | return false
  let some p := SpeciesEditProperties.parse ts | return false
  return SpeciesEditProperties.check p

private def arraySpeciesProperty (body : String) : Bool := Id.run do
  let .ok ts := SpeciesProperties.lexAll body | return false
  let some p := SpeciesProperties.parse ts | return false
  return SpeciesProperties.check p

private def arraySpecies (body : String) : Option String := do
  let .ok ts := SpeciesScripts.lexAll body | none
  if let some ss := SpeciesScripts.parse false ts then
    guard (SpeciesScripts.check false ss)
    return "arraySpecies"
  let ss ← SpeciesScripts.parse true ts
  guard (SpeciesScripts.check true ss)
  return "arraySpeciesRealm"

private def parameterScopeCandidate (body : String) : Bool :=
  match ParameterScope.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ParameterScope.parse ts with
    | some p => p.check
    | none => false

private def argumentDefaultsCandidate (body : String) : Bool :=
  match ArgumentDefaults.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ArgumentDefaults.parse ts with
    | some p => p.check
    | none => false

private def argumentEscape (body : String) : Bool := Id.run do
  let .ok ts := ArgumentEscape.lexAll body | return false
  let some p := ArgumentEscape.parse ts | return false
  return ArgumentEscape.check p

private def arraySetter (body : String) : Bool := Id.run do
  let .ok ts := SetterScripts.lexAll body | return false
  let some ss := SetterScripts.parse ts | return false
  return SetterScripts.check ss

private def arrayAccessor (body : String) : Bool := Id.run do
  let .ok ts := AccessorScripts.lexAll body | return false
  let some ss := AccessorScripts.parse ts | return false
  return AccessorScripts.check ss

private def arrayForward (body : String) : Bool := Id.run do
  let .ok ts := ForwardScripts.lexAll body | return false
  let some ss := ForwardScripts.parse ts | return false
  return ForwardScripts.check ss

private def arrayCallbackFrames (body : String) : Bool := Id.run do
  let .ok ts := FrameScripts.lexAll body | return false
  let some ss := FrameScripts.parse ts | return false
  return FrameScripts.check ss

private def inheritedCallback (body : String) : Bool := Id.run do
  let .ok ts := InheritedScripts.lexAll body | return false
  let some p := InheritedScripts.parse ts | return false
  return InheritedScripts.check p

private def arrayCallback (body : String) : Bool := Id.run do
  let .ok ts := CallbackScripts.lexAll body | return false
  let some ss := CallbackScripts.parse ts | return false
  return CallbackScripts.check ss

private def callbackBranch (body : String) : Bool := Id.run do
  let .ok ts := BranchScripts.lexAll body | return false
  let some ss := BranchScripts.parse ts | return false
  return BranchScripts.check ss

private def searchEffects (body : String) : Bool := Id.run do
  let .ok ts := SearchEffects.lexAll body | return false
  let some ss := SearchEffects.parse ts | return false
  return !ss.isEmpty && SearchEffects.check ss

private def arraySearch (body : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll body | return false
  let some ss := SearchScripts.parse ts | return false
  return !ss.isEmpty && SearchScripts.check ss

private def arrayLiteral (body : String) : Bool := Id.run do
  let .ok ts := LiteralScripts.lexAll body | return false
  let some ss := LiteralScripts.parse ts | return false
  return !ss.isEmpty && LiteralScripts.check ss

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

private def promiseMethod (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := PromiseMethod.lexAll body | return false
  let some p := PromiseMethod.parse ts | return false
  return p.check helper

private def asyncForBinding (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := AsyncForBinding.lexAll body | return false
  let some p := AsyncForBinding.parse ts | return false
  return p.check helper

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

private def arraySpeciesProbe (body : String) : Bool := Id.run do
  let .ok ts := SpeciesProbes.lexAll body | return false
  let some p := SpeciesProbes.parse ts | return false
  return SpeciesProbes.check p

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
  if kind = "moduleAsyncThen" then return name.isEmpty && ModuleThen.check ⟨.module,false⟩ files.toList
  if kind = "asyncThen" || kind = "asyncThenGlobal" then
    return name.isEmpty && ModuleThen.check ⟨.script false,kind == "asyncThenGlobal"⟩ files.toList
  if kind = "moduleAsyncDynamic" then return name.isEmpty && ModuleDynamic.check .module none files.toList
  if kind = "asyncDynamic" then return name.isEmpty && ModuleDynamic.check (.script false) none files.toList
  if kind = "asyncMissing" then
    return name.isEmpty && ModuleDynamic.check (.script false) (some "./THIS_FILE_DOES_NOT_EXIST.js") files.toList
  if kind = "moduleAsyncTree" then return name.isEmpty && ModuleTree.check files.toList
  if kind = "moduleNames" then return name.isEmpty && ModuleNames.check files.toList
  if kind = "moduleMeta" then return name.isEmpty && ModuleMeta.check files.toList
  if kind = "moduleNamespace" then return name.isEmpty && ModuleNamespace.check files.toList
  if kind = "moduleGlobal" then return name.isEmpty && ModuleGlobal.check files.toList
  if kind = "moduleLive" then return name.isEmpty && ModuleLive.check files.toList
  if kind = "resolution" then
    return name == "SyntaxError" && Modules.checkGraph files.toList .resolution
  let some e := Runtime.errorName name | return false
  return Modules.checkGraph files.toList (.runtime e)

private def privateScopeCandidate (body : String) : Bool :=
  match Classes.PrivateScope.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.PrivateScope.parse ts with
    | some p => p.check
    | none => false

private def privateGeneratorCandidate (helpers : Bool) (body : String) : Bool :=
  match Classes.PrivateGenerator.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.PrivateGenerator.parse ts with
    | some p => p.check helpers
    | none => false

private def asyncForYieldCandidate (body : String) : Bool := Id.run do
  let .ok ts := AsyncForYield.lexAll body | return false
  let some p := AsyncForYield.parse ts | return false
  return p.all

private def asyncTicksCandidate (body : String) : Bool := Id.run do
  let .ok ts := AsyncTicks.lexAll body | return false
  let some p := AsyncTicks.parse ts | return false
  return p.check

private def defaultsCandidate (body : String) : Bool :=
  match Defaults.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Defaults.parse ts with
    | some p => p.check
    | none => false

private def arrayJoin (body : String) : Bool := Id.run do
  let .ok tokens := JoinScripts.lexAll body | return false
  let some program := JoinScripts.parse tokens | return false
  return JoinScripts.check program

private def arraySort (withCompare : Bool) (body : String) : Bool := Id.run do
  let .ok ts := SortScripts.lexAll body | return false
  let some program := SortScripts.parse ts | return false
  return SortScripts.check withCompare program

private def arrayConcat (withCompare : Bool) (body : String) : Bool := Id.run do
  let .ok tokens := ConcatScripts.lexAll body | return false
  let some program := ConcatScripts.parse tokens | return false
  return ConcatScripts.check withCompare program

private def arrayRange (withCompare : Bool) (body : String) : Bool := Id.run do
  let .ok tokens := RangeScripts.lexAll body | return false
  let some program := RangeScripts.parse tokens | return false
  return RangeScripts.check withCompare program

private def arrayEdit (body : String) : Bool := Id.run do
  let .ok tokens := EditScripts.lexAll body | return false
  let some program := EditScripts.parse tokens | return false
  return EditScripts.check program

private def admitsAsyncLet (body : String) : Bool := Id.run do
  let .ok ts := AsyncLet.lexAll body | return false
  let some p := AsyncLet.parse false ts | return false
  return p.check

private def admitsAsyncHead (body : String) : Bool := Id.run do
  let .ok ts := AsyncHead.lexAll body | return false
  let some p := AsyncHead.parse ts | return false
  return p.check

private def admitsAsyncNull (body : String) : Bool := Id.run do
  let .ok ts := AsyncNull.lexAll body | return false
  let some p := AsyncNull.parse ts | return false
  return p.check

private def argumentCalls (asyncFlag : Bool) (body : String) : Bool := Id.run do
  let .ok ts := ArgumentCalls.lexAll body | return false
  let some p := ArgumentCalls.parse ts | return false
  return p.check asyncFlag

private def asyncClassBare (body : String) : Bool := Id.run do
  let .ok ts := AsyncClassAll.lexAll body | return false
  let some p := AsyncClassBare.parse ts | return false
  return p.check

private def asyncClassAll (body : String) : Bool := Id.run do
  let .ok ts := AsyncClassAll.lexAll body | return false
  let some p := AsyncClassAll.parse ts | return false
  return p.check

private def asyncElements (body : String) : Bool := Id.run do
  let .ok ts := AsyncElements.lexAll body | return false
  let some p := AsyncElements.read ts | return false
  return p.check

private def asyncPromiseIter (body : String) : Bool := Id.run do
  let .ok ts := AsyncPromiseIter.lexAll body | return false
  let some p := AsyncPromiseIter.parse ts | return false
  return p.check

private def asyncPromiseInvoke (body : String) : Bool := Id.run do
  let .ok ts := AsyncPromiseInvoke.lexAll body | return false
  let some p := AsyncPromiseInvoke.parse ts | return false
  return p.check

private def asyncPromiseResolve (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := AsyncPromiseResolve.lexAll body | return false
  let some p := AsyncPromiseResolve.parse helper ts | return false
  return p.check

private def asyncThenable (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := AsyncThenable.lexAll body | return false
  let some p := AsyncThenable.parse helper ts | return false
  return p.check

private def asyncPromiseDispatch (body : String) : Bool := Id.run do
  let .ok ts := AsyncPromiseDispatch.lexAll body | return false
  let some p := AsyncPromiseDispatch.parse ts | return false
  return p.check

private def promiseReaction (helper : Bool) (mode : Destructuring.Write.Modes) (body : String) : Bool :=
  match AsyncPromiseReaction.lexAll body with
  | .error _ => false
  | .ok ts =>
    match AsyncPromiseReaction.parse helper ts with
    | some p => AsyncPromiseReaction.check mode p
    | none => false

private def promiseFinally (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := AsyncPromiseFinally.lexAll body | return false
  let some p := AsyncPromiseFinally.parse helper ts | return false
  return p.check

private def promiseCapability (body : String) : Bool := Id.run do
  let .ok ts := AsyncPromiseCapability.lexAll body | return false
  let some p := AsyncPromiseCapability.parse ts | return false
  return p.check

private def promisePrototype (body : String) : Bool := Id.run do
  let .ok ts := AsyncPromisePrototype.lexAll body | return false
  let some p := AsyncPromisePrototype.parse ts | return false
  return p.check

private def promiseInputs (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := AsyncPromiseInputs.lexAll body | return false
  let some p := AsyncPromiseInputs.parse helper ts | return false
  return p.check

private def promiseMixed (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := AsyncPromiseMixed.lexAll body | return false
  let some p := AsyncPromiseMixed.parse helper ts | return false
  return p.check

private def promiseTry (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := AsyncPromiseTry.lexAll body | return false
  let some p := AsyncPromiseTry.parse helper ts | return false
  return p.check

private def chooseAsync (kind mode header body : String) : Option String := do
  guard (headerOK header)
  let helper := kind == "asyncBindingProperties"
  if !helper then
    if asynchronous body then return "async"
    if asyncGen body then return "asyncGen"
    if mode == "both" && asyncParams body then return "asyncParams"
    if mode == "both" && asyncClassBare body then return "asyncClassBare"
    if mode == "both" && argumentCalls true body then return "asyncArgumentCalls"
    if mode == "both" && asyncReject body then return "asyncReject"
    if mode == "both" && asyncDelegate body then return "asyncDelegate"
    if asyncClose body then return "asyncClose"
    if mode == "both" && admitsAsyncHead body then return "asyncHead"
    if asyncForYieldCandidate body then return "asyncForYield"
  if helper && mode == "both" && asyncElements body then return "asyncElements"
  if helper && mode == "both" && asyncClassAll body then return "asyncClassAll"
  if asyncBinding helper body then return if helper then "asyncBindingProperties" else "asyncBinding"
  if asyncForBinding helper body then return if helper then "asyncForBindingProperties" else "asyncForBinding"
  if !helper && promiseMethod false body then return "asyncPromiseMethod"
  if !helper && mode == "both" && asyncPromiseIter body then return "asyncPromiseIter"
  if !helper && mode == "both" && asyncPromiseInvoke body then return "asyncPromiseInvoke"
  if !helper && mode == "both" && asyncPromiseDispatch body then return "asyncPromiseDispatch"
  if !helper && mode == "both" && asyncThenable false body then return "asyncThenable"
  if !helper && mode == "both" && asyncPromiseResolve false body then return "asyncPromiseResolve"
  let modes : Destructuring.Write.Modes ← match mode with
    | "both" => some .both
    | "strict" => some .strict
    | "sloppy" => some .sloppy
    | _ => none
  if !helper && promiseReaction false modes body then return "asyncPromiseReaction"
  if !helper && mode == "both" && promiseFinally false body then return "asyncPromiseFinally"
  if !helper && mode == "both" && promiseCapability body then return "asyncPromiseCapability"
  if !helper && mode == "both" && promisePrototype body then return "asyncPromisePrototype"
  if !helper && mode == "both" && promiseMixed false body then return "asyncPromiseMixed"
  if !helper && mode == "both" && promiseInputs false body then return "asyncPromiseInputs"
  let .ok ts := AsyncForWrite.lexAll body | none
  let p ← AsyncForWrite.parse ts
  guard (p.all modes helper)
  return if helper then "asyncForWriteProperties" else "asyncForWrite"

private def choosePattern (kind mode header body : String) : Option String := do
  guard (headerOK header)
  let helper := kind == "bindingProperties" || kind == "writeCompareProperties"
  if kind != "writeCompareProperties" && binding helper body then return kind
  let modes : Destructuring.Write.Modes ← match mode with
    | "both" => some .both
    | "strict" => some .strict
    | "sloppy" => some .sloppy
    | _ => none
  if kind == "binding" then
    if let .ok tokens := Destructuring.lexAll body then
      if let some p := Destructuring.LoopExit.parse tokens then
        if p.check then return "loopExit"
  let .ok ts := Destructuring.Write.lexAll body | none
  if kind == "binding" then
    if let some p := Destructuring.Yielding.parse ts then
      if p.all then return "yieldAssignment"
  let p ← Destructuring.Write.parse ts
  guard (p.all modes helper)
  match kind with
  | "binding" => some "write"
  | "bindingProperties" => some "writeProperties"
  | "bindingCompare" => some "writeCompare"
  | "writeCompareProperties" => some kind
  | _ => none

private def functionMetadataCandidate (body : String) : Bool :=
  match FunctionMetadata.lexAll body with
  | .error _ => false
  | .ok ts =>
    match FunctionMetadata.parse ts with
    | some p => p.check
    | none => false

private def moduleAwait (body : String) : Bool := Id.run do
  let .ok ts := ModuleAwait.lexAll body | return false
  let some p := ModuleAwait.parse ts | return false
  return ModuleAwait.check p

private def moduleJobs (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := ModuleJobs.lexAll body | return false
  let some p := ModuleJobs.parse ts | return false
  return ModuleJobs.check helper p

private def moduleAsync (body : String) : Bool := Id.run do
  let .ok ts := ModuleAsync.lexAll body | return false
  let some p := ModuleAsync.parse ts | return false
  return ModuleAsync.check p

private def moduleLocal (body : String) : Bool := Id.run do
  let .ok ts := ModuleLocal.lexAll body | return false
  let some p := ModuleLocal.parse ts | return false
  return ModuleLocal.check p

private def typedArrayProperty (body : String) : Bool := Id.run do
  let .ok ts := TypedArrayProperties.lexAll body | return false
  let some p := TypedArrayProperties.parse ts | return false
  return TypedArrayProperties.check p

private def typedArrayConstructor (body : String) : Bool := Id.run do
  let .ok ts := Arrow.lexAll body | return false
  let some program := TypedArrayConstructors.parse ts | return false
  return TypedArrayConstructors.check program

private def typedArrayInheritance (body : String) : Bool := Id.run do
  let .ok ts := TypedArrayInheritance.lexAll body | return false
  let some p := TypedArrayInheritance.parse ts | return false
  return TypedArrayInheritance.check p

private def typedArrayResize (body : String) : Bool := Id.run do
  let .ok ts := TypedArrayResize.lexAll body | return false
  let some p := TypedArrayResize.parse ts | return false
  return TypedArrayResize.check p

private def typedArrayIndex (detach : Bool) (body : String) : Bool := Id.run do
  let .ok ts := TypedArrayIndex.lexAll body | return false
  let some p := TypedArrayIndex.parse ts | return false
  return p.detach == detach && TypedArrayIndex.check p

private def typedArrayOrdinary (detach : Bool) (body : String) : Bool := Id.run do
  let .ok ts := TypedArrayOrdinary.lexAll body | return false
  let some p := TypedArrayOrdinary.parse ts | return false
  return p.detach == detach && TypedArrayOrdinary.check p

private def typedArrayDelete (detached : Bool) (mode body : String) : Bool := Id.run do
  let .ok ts := TypedArrayDelete.lexAll body | return false
  let some p := TypedArrayDelete.parse ts | return false
  if p.detach != detached then return false
  if mode == "strict" then return TypedArrayDelete.check true p
  if mode == "sloppy" then return TypedArrayDelete.check false p
  return TypedArrayDelete.check false p && TypedArrayDelete.check true p

private def typedArrayUpdate (body : String) : Bool := Id.run do
  let .ok ts := TypedArrayUpdate.lexAll body | return false
  let some p := TypedArrayUpdate.parse ts | return false
  return TypedArrayUpdate.check p

private def typedArrayDirectWrite (body : String) : Bool := Id.run do
  let .ok ts := TypedArrayDirectWrite.lexAll body | return false
  let some p := TypedArrayDirectWrite.parse ts | return false
  return TypedArrayDirectWrite.check p

private def typedArrayIndexRealm (body : String) : Bool := Id.run do
  let .ok ts := TypedArrayIndexRealm.lexAll body | return false
  let some p := TypedArrayIndexRealm.parse ts | return false
  return TypedArrayIndexRealm.check p

private def typedArrayBrand (body : String) : Bool := Id.run do
  let .ok ts := TypedArrayBrands.lexAll body | return false
  let some p := TypedArrayBrands.parse ts | return false
  return TypedArrayBrands.check p

private def asyncPromiseOrder (compare : Bool) (body : String) : Bool := Id.run do
  let .ok ts := AsyncPromiseOrder.lexAll body | return false
  let some p := AsyncPromiseOrder.parse compare ts | return false
  return p.check

private def candidate (kind header body : String) (mode : String := "both") : Option String :=
  match kind with
  | "moduleLive" =>
    if graph kind header body then some kind
    else if graph "moduleNamespace" header body then some "moduleNamespace"
    else if graph "moduleMeta" header body then some "moduleMeta"
    else if graph "moduleNames" header body then some "moduleNames"
    else none
  | "moduleAsyncTree" =>
    if graph kind header body then some kind
    else if graph "moduleAsyncDynamic" header body then some "moduleAsyncDynamic"
    else if graph "moduleAsyncThen" header body then some "moduleAsyncThen"
    else none
  | "asyncDynamic" =>
    if graph kind header body then some kind
    else if graph "asyncThen" header body then some "asyncThen"
    else none
  | "resolution" | "moduleRuntime" | "moduleGlobal" | "moduleNamespace" | "moduleNames" | "moduleMeta"
  | "moduleAsyncDynamic" | "asyncMissing" | "moduleAsyncThen" | "asyncThen" | "asyncThenGlobal" =>
    if graph kind header body then some kind else none
  | "rawErrors" => if Negative.RawErrors.rejects body then some kind else none
  | "moduleAsync" =>
    if !headerOK header then none
    else if moduleAsync body then some kind
    else if moduleJobs false body then some "moduleAsyncLoop"
    else none
  | "moduleAsyncTicks" =>
    if headerOK header && moduleJobs true body then some kind else none
  | "moduleLocal" =>
    if !headerOK header then none
    else if moduleLocal body then some kind
    else if moduleAwait body then some "moduleAwait"
    else none
  | "moduleErrors" => if Negative.ModuleErrors.rejects (header ++ body) then some kind else none
  | "runtime" => if runtime header body then some kind else none
  | "sloppy" => negative false (header ++ body)
  | "strict" => negative true (header ++ body)
  | "letLoop" => if headerOK header && admitsAsyncLet body then some kind else none
  | "asyncPromiseTryArgs" =>
    if headerOK header && promiseTry true body then some kind else none
  | "asyncNull" =>
    if !headerOK header then none
    else if admitsAsyncNull body then some kind
    else if promiseTry false body then some "asyncPromiseTry"
    else if asyncPromiseResolve true body then some "asyncPromiseResolveHelper"
    else none
  | "positive" =>
    if !headerOK header then none
    else if positive body then some kind
    else if classBindingsCandidate body then some "classBindings"
    else if computedAbruptCandidate body then some "computedAbrupt"
    else none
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
  | "generatorPatternThrow" =>
    if headerOK header && generatorPatternThrow body then some kind else none
  | "arraySort" | "arraySortCompare" =>
    if headerOK header && arraySort (kind == "arraySortCompare") body then some kind else none
  | "arrayConcatCompare" =>
    if headerOK header && arrayConcat true body then some kind else none
  | "arrayRangeCompare" =>
    if headerOK header && arrayRange true body then some kind else none
  | "arrayScript" =>
    if !headerOK header then none
    else if arrays body then some kind
    else if isArray body then some "isArrayScript"
    else if arrayLiteral body then some "arrayLiteral"
    else if arraySearch body then some "arraySearch"
    else if searchEffects body then some "searchEffects"
    else if arrayCallback body then some "arrayCallback"
    else if callbackBranch body then some "callbackBranch"
    else if inheritedCallback body then some "inheritedCallback"
    else if arrayCallbackFrames body then some "arrayCallbackFrames"
    else if arrayForward body then some "arrayForward"
    else if arrayAccessor body then some "arrayAccessor"
    else if arraySetter body then some "arraySetter"
    else if argumentDefaultsCandidate body then some "argumentDefaults"
    else if argumentEscape body then some "argumentEscape"
    else if let some profile := arraySpecies body then some profile
    else if classBindingsCandidate body then some "classBindings"
    else if classForbiddenCandidate body then some "classForbidden"
    else if functionForbiddenCandidate body then some "functionForbidden"
    else if arrayEdit body then some "arrayEdit"
    else if arrayConcat false body then some "arrayConcat"
    else if let some profile := arraySpeciesEdit body then some profile
    else if arraySpeciesCapture body then some "arraySpeciesCapture"
    else if arrayJoin body then some "arrayJoin"
    else if arrayRange false body then some "arrayRange"
    else if classComputedCandidate body then some "classComputed"
    else if computedDecimalCandidate body then some "computedDecimal"
    else if computedAbruptCandidate body then some "computedAbrupt"
    else if computedYieldCandidate body then some "computedYield"
    else if positive body then some "positive"
    else none
  | "typedArrayProperty" | "typedArrayPropertyReverse" =>
    if headerOK header && typedArrayProperty body then some kind else none
  | "typedArrayConstructor" =>
    if headerOK header && typedArrayConstructor body then some kind else none
  | "typedArrayDeleteStrict" | "typedArrayDeleteSloppy" =>
    let mode := if kind == "typedArrayDeleteStrict" then "strict" else "sloppy"
    if headerOK header && typedArrayDelete false mode body then some kind else none
  | "typedArrayBrand" =>
    if !headerOK header then none
    else if typedArrayBrand body then some kind
    else if typedArrayResize body then some "typedArrayResize"
    else if typedArrayInheritance body then some "typedArrayInheritance"
    else if typedArrayIndex false body then some "typedArrayIndex"
    else if typedArrayOrdinary false body then some "typedArrayOrdinary"
    else if typedArrayDelete false "both" body then some "typedArrayDelete"
    else if typedArrayUpdate body then some "typedArrayUpdate"
    else none
  | "asyncPromiseOrderCompare" =>
    if headerOK header && asyncPromiseOrder true body then some kind else none
  | "asyncPromiseSequence" =>
    if !headerOK header then none
    else if promiseMethod true body then some kind
    else if mode == "both" && asyncThenable true body then some "asyncThenableHelper"
    else if mode == "both" && asyncPromiseOrder false body then some "asyncPromiseOrder"
    else if mode == "both" && promiseReaction true .both body then some "asyncPromiseReactionHelper"
    else if mode == "both" && promiseMixed true body then some "asyncPromiseMixedHelper"
    else if mode == "both" && promiseInputs true body then some "asyncPromiseInputsHelper"
    else none
  | "asyncBindingCompare" =>
    if !headerOK header then none
    else if asyncBinding false body then some kind
    else if asyncTicksCandidate body then some "asyncTicks"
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
  | "classStampLog" => if headerOK header && classStampCandidate true body then some kind else none
  | "classElements" => if headerOK header && classElementsCandidate body then some kind else none
  | "classComputed" =>
    if !headerOK header then none
    else if generatorParamThrow body then some "generatorParamThrow"
    else if classComputedCandidate body then some kind
    else if argumentEscape body then some "argumentEscape"
    else if objectDefaultsCandidate body then some "objectDefaults"
    else if parameterScopeCandidate body then some "parameterScope"
    else if classBindingsCandidate body then some "classBindings"
    else if classForbiddenCandidate body then some "classForbidden"
    else if functionForbiddenCandidate body then some "functionForbidden"
    else if classPrivateEvalCandidate body then some "classPrivateEval"
    else if computedDecimalCandidate body then some "computedDecimal"
    else if computedAbruptCandidate body then some "computedAbrupt"
    else if computedYieldCandidate body then some "computedYield"
    else if defaultsCandidate body then some "defaults"
    else none
  | "promiseTry" =>
    if headerOK header && synchronousTry body then some kind else none
  | "proxyOrigin" =>
    if headerOK header && proxyOriginCandidate 0 body then some kind else none
  | "protoRealm" | "proxyOriginRealm" =>
    if !headerOK header then none
    else if kind == "proxyOriginRealm" && proxyOriginCandidate 1 body then some kind
    else if protoRealmCandidate body then some "protoRealm"
    else if classFactoryCandidate true body then some "classFactoryRealm"
    else functionOrigin body
  | "classFactoryRealm" =>
    if headerOK header && classFactoryCandidate true body then some kind else none
  | "classes" =>
    if !headerOK header then none
    else if classes body then some kind
    else if privateGeneratorCandidate false body then some "privateGenerator"
    else if privateScopeCandidate body then some "privateScope"
    else if classStampCandidate false body then some "classStamp"
    else if classFactoryCandidate false body then some "classFactory"
    else if mode == "both" && generatorParamThrow body then some "generatorParamThrow"
    else if classPrivateEvalCandidate body then some "classPrivateEval"
    else if classEvalCandidate mode body then some "classEval"
    else if classFreshCandidate body then some "classFresh"
    else if classGrammarCandidate false body then some "classGrammar"
    else if parameterScopeCandidate body then some "parameterScope"
    else if argumentDefaultsCandidate body then some "argumentDefaults"
    else if classReturnCandidate body then some "classReturn"
    else if classBindingsCandidate body then some "classBindings"
    else if classForbiddenCandidate body then some "classForbidden"
    else if functionForbiddenCandidate body then some "functionForbidden"
    else if defaultsCandidate body then some "defaults"
    else if heritageCandidate body then some "heritage"
    else if classComputedCandidate body then some "classComputed"
    else if computedDecimalCandidate body then some "computedDecimal"
    else if computedAbruptCandidate body then some "computedAbrupt"
    else if computedYieldCandidate body then some "computedYield"
    else none
  | "argumentCalls" => if headerOK header && argumentCalls false body then some kind else none
  | "directConstructors" => if headerOK header && direct body then some kind else none
  | "constructors" =>
    if !headerOK header then none
    else if constructors body then some kind
    else if arraySpeciesProbe body then some "arraySpeciesProbe"
    else none
  | "properties" =>
    if !headerOK header then none
    else if properties body then some kind
    else if arraySpeciesProperty body then some "arraySpeciesProperty"
    else if arraySpeciesEditProperty body then some "arraySpeciesEditProperty"
    else if constants body then some "constants"
    else if classProperties body then some "classProperties"
    else if fieldPropertiesCandidate body then some "fieldProperties"
    else if classGrammarCandidate true body then some "classGrammarProperties"
    else if functionMetadataCandidate body then some "functionMetadata"
    else if privateGeneratorCandidate true body then some "privateGeneratorProperties"
    else none
  | _ => match kind.splitOn "/" with
    | [k,m] =>
      if k == "async" || k == "asyncBindingProperties" then chooseAsync k m header body
      else choosePattern k m header body
    | _ => none

private def scopeEvalCandidate (wanted : Destructuring.Write.Modes) (body : String) : Bool :=
  match ScopeEval.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ScopeEval.parse ts with
    | some p => ScopeEval.check wanted p
    | none => false

private def descriptorCandidate (mode : String) (helpers : Bool) (header body : String) :
    Option String := do
  guard (headerOK header)
  let wanted : Destructuring.Write.Modes ← match mode with
    | "both" => some .both
    | "strict" => some .strict
    | "sloppy" => some .sloppy
    | _ => none
  if objectLiteralCandidate helpers body then
    return if helpers then "objectLiteralProperties" else "objectLiteral"
  if !helpers && scopeEvalCandidate wanted body then return "scopeEval"
  let .ok ts := SearchScripts.lexAll body | none
  if let some p := ArgumentScripts.parseProgram ts then
    if ArgumentScripts.check wanted helpers p then
      return if helpers then "argumentMapProperties" else "argumentMap"
  if let some p := UnmappedScripts.parseProgram ts then
    if UnmappedScripts.check wanted helpers p then
      return if helpers then "unmappedProperties" else "unmapped"
  if let some p := ArgumentProbes.parseProgram ts then
    if ArgumentProbes.check wanted helpers p then
      return if helpers then "argumentProbesProperties" else "argumentProbes"
  if let some p := ArgumentContexts.parseProgram ts then
    if ArgumentContexts.check wanted helpers p then
      return if helpers then "argumentContextsProperties" else "argumentContexts"
  if let some p := LegacyCaller.parseProgram ts then
    if !helpers && LegacyCaller.check wanted helpers p then
      return "legacyCaller"
  if let some p := EvalErrors.parseProgram ts then
    if !helpers && EvalErrors.check wanted helpers p then
      return "evalErrors"
  let p ← DescriptorScripts.parse ts
  guard (DescriptorScripts.check wanted helpers p)
  return if helpers then "descriptorProperties" else "descriptor"

private def typedConcrete (kind body : String) : Option String := do
  let (helper,profile) ← match kind with
    | "positive" => some (none,"typedArrayConcrete")
    | "properties" => some (some "propertyHelper.js","typedArrayConcreteProperty")
    | "constructors" => some (some "isConstructor.js","typedArrayConcreteConstructor")
    | _ => none
  let .ok ts := TypedArrayConcrete.lexAll body | none
  let p ← TypedArrayConcrete.parse ts
  guard (TypedArrayConcrete.requires p == helper && TypedArrayConcrete.check p)
  return profile

private def proxyPrototypeCandidate (body : String) : Bool :=
  match ProxyPrototype.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ProxyPrototype.parse ts with
    | some p => p.check
    | none => false

private def intrinsicIntegrityCandidate (body : String) : Bool :=
  match IntrinsicIntegrity.lexAll body with
  | .error _ => false
  | .ok ts =>
    match IntrinsicIntegrity.parse ts with
    | some p => p.check
    | none => false

private def intrinsicOwnCandidate (body : String) : Bool :=
  match IntrinsicOwn.lexAll body with
  | .error _ => false
  | .ok ts =>
    match IntrinsicOwn.parse ts with
    | some p => p.check
    | none => false

private def ownCheckCandidate (body : String) : Bool :=
  match OwnCheck.lexAll body with
  | .error _ => false
  | .ok ts =>
    match OwnCheck.parse ts with
    | some p => p.check
    | none => false

private def withScopeTailCandidate (body : String) : Bool :=
  match WithScope.lexAll body with
  | .error _ => false
  | .ok ts =>
    match WithScope.parse ts with
    | some p => WithScopeTail.check p
    | none => false

private def withScopeCandidate (body : String) : Bool :=
  match WithScope.lexAll body with
  | .error _ => false
  | .ok ts =>
    match WithScope.parse ts with
    | some p => p.check
    | none => false

private def typedArrayConversion (body : String) : Bool := Id.run do
  let .ok ts := TypedArrayConversion.lexAll body | return false
  let some p := TypedArrayConversion.parse ts | return false
  return TypedArrayConversion.check p

private def proxyWithCandidate (helper : ProxyWith.Helpers) (body : String) : Bool :=
  match ProxyWith.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ProxyWith.parse ts with
    | some p => p.check helper
    | none => false

private def proxyCallCandidate (helper : Bool) (body : String) : Bool :=
  match ProxyCall.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ProxyCall.parse ts with
    | some p => p.check helper
    | none => false

private def promiseTail (body : String) : Bool := Id.run do
  let .ok ts := PromiseTail.lexAll body | return false
  let some p := PromiseTail.parse ts | return false
  return p.check

private def promiseIdentity (body : String) : Bool := Id.run do
  let .ok ts := PromiseIdentity.lexAll body | return false
  let some p := PromiseIdentity.parse ts | return false
  return p.check

private def promiseFollow (body : String) : Bool := Id.run do
  let .ok ts := PromiseFollow.lexAll body | return false
  let some p := PromiseFollow.parse ts | return false
  return PromiseFollow.check p

private def promiseBirth (mode : Destructuring.Write.Modes) (body : String) : Bool := Id.run do
  let .ok ts := PromiseBirth.lexAll body | return false
  let some p := PromiseBirth.parse ts | return false
  return PromiseBirth.check mode p

private def promiseSurface (helper : PromiseSurface.Helpers) (body : String) : Bool := Id.run do
  let .ok ts := PromiseSurface.lexAll body | return false
  let some f := PromiseSurface.parse ts | return false
  return f.check helper

private def promiseLift (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := PromiseLift.lexAll body | return false
  let some f := PromiseLift.parse ts | return false
  return f.check helper

private def promiseFlow (body : String) : Bool := Id.run do
  let .ok ts := PromiseFlow.lexAll body | return false
  let some f := PromiseFlow.parse ts | return false
  return f.check

private def promiseBarrier (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := PromiseBarrier.lexAll body | return false
  let some f := PromiseBarrier.parse ts | return false
  return f.check helper

private def promiseExecutor (body : String) : Bool := Id.run do
  let .ok ts := PromiseExecutor.lexAll body | return false
  let some f := PromiseExecutor.parse ts | return false
  return f.check

private def promiseCallable (helper : PromiseCallable.Helpers) (body : String) : Bool := Id.run do
  let .ok ts := PromiseCallable.lexAll body | return false
  let some f := PromiseCallable.parse ts | return false
  return f.check helper

private def promiseStatic (body : String) : Bool := Id.run do
  let .ok ts := PromiseStatic.lexAll body | return false
  let some f := PromiseStatic.parse ts | return false
  return f.check

private def dataViewHelpers (helper : DataViewHelpers.Helper) (body : String) : Bool := Id.run do
  let .ok ts := DataViewHelpers.lexAll body | return false
  let some p := DataViewHelpers.parse ts | return false
  return p.helper == helper && DataViewHelpers.check p

private def dataViewConversion (body : String) : Bool := Id.run do
  let .ok ts := DataViewConversion.lexAll body | return false
  let some p := DataViewConversion.parse ts | return false
  return DataViewConversion.check p

private def dataViewPrimitive (body : String) : Bool := Id.run do
  let .ok ts := DataViewPrimitive.lexAll body | return false
  let some p := DataViewPrimitive.parse ts | return false
  return DataViewPrimitive.check p

private def dataViewShared (body : String) : Bool := Id.run do
  let .ok ts := DataViewShared.lexAll body | return false
  let some p := DataViewShared.parse ts | return false
  return DataViewShared.check p

private def dataViewAccess (properties : Bool) (body : String) : Bool := Id.run do
  let .ok ts := DataViewAccess.lexAll body | return false
  let some p := DataViewAccess.parse ts | return false
  return p.helper == properties && DataViewAccess.check p

private def dataViewDirect (body : String) : Bool := Id.run do
  let .ok ts := DataViewDirect.lexAll body | return false
  let some p := DataViewDirect.parse ts | return false
  return DataViewDirect.check p

private def dataViewConstruct (host : Bool) (body : String) : Bool := Id.run do
  let .ok ts := DataViewConstruct.lexAll body | return false
  let some p := DataViewConstruct.parse ts | return false
  return p.host == host && DataViewConstruct.check p

private def proxyCreateCandidate (helper : ProxyCreate.Helpers) (body : String) : Bool :=
  match ProxyCreate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ProxyCreate.parse ts with
    | some p => p.check helper
    | none => false

private def proxyEffectsCandidate (required : Destructuring.Write.Modes) (body : String) : Bool :=
  match ProxyEffects.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ProxyEffects.parse ts with
    | some p => ProxyEffects.check required p
    | none => false

private def dataViewResize (body : String) : Bool := Id.run do
  let .ok ts := DataViewResize.lexAll body | return false
  let some p := DataViewResize.parse ts | return false
  return DataViewResize.check p

private def dataViewBrand (body : String) : Bool := Id.run do
  let .ok ts := DataViewBrand.lexAll body | return false
  let some p := DataViewBrand.parse ts | return false
  return DataViewBrand.check p

private def typedArrayDetach (body : String) : Bool := Id.run do
  let .ok ts := TypedArrayDetach.lexAll body | return false
  let some p := TypedArrayDetach.parse ts | return false
  return TypedArrayDetach.check p

private def dataViewDetach (body : String) : Bool := Id.run do
  let .ok ts := DataViewDetach.lexAll body | return false
  let some p := DataViewDetach.parse ts | return false
  return DataViewDetach.check p

private def dataViewRange (body : String) : Bool := Id.run do
  let .ok ts := DataViewRange.lexAll body | return false
  let some p := DataViewRange.parse ts | return false
  return DataViewRange.check p

private def yieldSpreadCandidate (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := YieldSpread.lexAll body | return false
  let some p := YieldSpread.parse ts | return false
  return p.usesCompare == helper && p.check

private def generatorControlCandidate (body : String) : Bool := Id.run do
  let .ok ts := GeneratorControl.lexAll body | return false
  let some p := GeneratorControl.parse ts | return false
  return p.check

private def generatorMetaCandidate (helper : GeneratorMeta.Helpers) (body : String) : Bool :=
  match GeneratorMeta.lexAll body with
  | .error _ => false
  | .ok ts =>
    match GeneratorMeta.parse ts with
    | some p => p.check helper
    | none => false

private def generatorMeta (kind body : String) : Option String := do
  let (helper, profile) ← match kind with
    | "positive" => some (GeneratorMeta.Helpers.plain, "generatorMeta")
    | "properties" => some (.property, "generatorMetaProperty")
    | "constructors" => some (.ctor, "generatorMetaConstructor")
    | _ => none
  guard (generatorMetaCandidate helper body)
  return profile

private def errorFamilyCandidate (helper : ErrorFamily.Helpers) (body : String) : Bool :=
  match ErrorFamily.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ErrorFamily.parse ts with
    | some p => p.check helper
    | none => false

private def throwTypeCandidate (helper : Bool) (body : String) : Bool :=
  match ThrowType.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ThrowType.parse ts with
    | some p => p.check helper && p.diagnostic helper
    | none => false

private def dataViewBytes (body : String) : Bool := Id.run do
  let .ok ts := DataViewBytes.lexAll body | return false
  let some p := DataViewBytes.parse ts | return false
  return DataViewBytes.check p

private def errorFamily (kind body : String) : Option String := do
  let (helper, profile) ← match kind with
    | "positive" => some (GeneratorMeta.Helpers.plain, "errorFamily")
    | "properties" => some (.property, "errorFamilyProperty")
    | "constructors" => some (.ctor, "errorFamilyConstructor")
    | _ => none
  guard (errorFamilyCandidate helper body)
  return profile

private def primary (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["asyncPromiseFinallyConstructor"] =>
    if headerOK header && promiseFinally true body then some kind else none
  | ["throwType"] | ["throwTypeHelper"] =>
    if headerOK header && throwTypeCandidate (kind == "throwTypeHelper") body then some kind else none
  | ["errorFamily",k] =>
    if !headerOK header then none
    else if let some profile := errorFamily k body then some profile
    else if k == "positive" && heritageCandidate body then some "heritage"
    else if k == "positive" && direct body then some "directConstructors"
    else candidate k header body
  | ["concrete",k] =>
    if !headerOK header then none
    else typedConcrete k body <|> candidate k header body <|>
      if k == "positive" && typedArrayDirectWrite body then some "typedArrayDirectWrite" else none
  | ["typedArrayDetach"] =>
    if !headerOK header then none
    else if typedArrayDetach body then some kind
    else if typedArrayIndex true body then some "typedArrayIndexDetach"
    else if typedArrayOrdinary true body then some "typedArrayOrdinaryDetach"
    else if typedArrayDelete true "both" body then some "typedArrayDeleteDetach"
    else if typedArrayIndexRealm body then some "typedArrayIndexRealm"
    else none
  | ["promiseBarrierHelper"] =>
    if headerOK header && promiseBarrier true body then some kind else none
  | ["promiseBirth","strict"] =>
    if headerOK header && promiseBirth .strict body then some "promiseBirth"
    else descriptorCandidate "strict" false header body
  | ["promiseBirth","sloppy"] =>
    if headerOK header && promiseBirth .sloppy body then some "promiseBirth"
    else descriptorCandidate "sloppy" false header body
  | ["promiseStatic",k] =>
    if !headerOK header then none
    else if k == "positive" && promiseStatic body then some "promiseStatic"
    else if k == "positive" && promiseExecutor body then some "promiseExecutor"
    else if k == "positive" && promiseBarrier false body then some "promiseBarrier"
    else if k == "positive" && promiseFlow body then some "promiseFlow"
    else if k == "positive" && promiseLift false body then some "promiseLift"
    else if k == "constructors" && promiseLift true body then some "promiseLiftConstructor"
    else if k == "positive" && promiseCallable .plain body then some "promiseCallable"
    else if k == "properties" && promiseCallable .property body then some "promiseCallableProperty"
    else if k == "constructors" && promiseCallable .ctor body then some "promiseCallableConstructor"
    else if k == "positive" && promiseBirth .both body then some "promiseBirth"
    else if k == "positive" && promiseFollow body then some "promiseFollow"
    else if k == "positive" && promiseIdentity body then some "promiseIdentity"
    else if k == "positive" && promiseTail body then some "promiseTail"
    else if k == "positive" && promiseSurface .plain body then some "promiseSurface"
    else if k == "properties" && promiseSurface .property body then some "promiseSurfaceHelper"
    else if k == "constructors" && promiseSurface .ctor body then some "promiseSurfaceConstructor"
    else candidate k header body
  | ["intrinsicIntegrity"] =>
    if !headerOK header then none
    else descriptorCandidate "both" false header body <|>
      if intrinsicIntegrityCandidate body then some kind else none
  | ["intrinsicOwn"] =>
    if !headerOK header then none
    else descriptorCandidate "both" false header body <|>
      if intrinsicOwnCandidate body then some kind else none
  | ["ownCheck"] =>
    if !headerOK header then none
    else descriptorCandidate "both" false header body <|>
      generatorMeta "positive" body <|>
      if ownCheckCandidate body then some kind else none
  | ["withScope"] =>
    if !headerOK header then none
    else if withScopeCandidate body then some kind
    else if withScopeTailCandidate body then some "withScopeTail"
    else descriptorCandidate "sloppy" false header body
  | ["typedArrayConversion"] =>
    if headerOK header && typedArrayConversion body then some kind else none
  | ["dataViewConversion"] =>
    if headerOK header && dataViewConversion body then some kind else none
  | ["proxyWith"] | ["proxyWithLog"] | ["proxyWithProperty"] =>
    let helper := if kind == "proxyWithLog" then ProxyWith.Helpers.logging
      else if kind == "proxyWithProperty" then .property else .plain
    if headerOK header && proxyWithCandidate helper body then some kind else none
  | ["proxyCallHelper"] =>
    if headerOK header && proxyCallCandidate true body then some kind else none
  | ["proxyCreate",k] =>
    if !headerOK header then none
    else if k == "properties" && proxyCreateCandidate .property body then some "proxyCreateProperty"
    else if k == "constructors" && proxyCreateCandidate .ctor body then some "proxyCreateConstructor"
    else candidate k header body
  | ["proxyEffects",mode] => do
    guard (headerOK header)
    let wanted : Destructuring.Write.Modes ← match mode with
      | "both" => some .both
      | "strict" => some .strict
      | "sloppy" => some .sloppy
      | _ => none
    if proxyEffectsCandidate wanted body then return "proxyEffects"
    guard (mode == "both")
    if proxyCreateCandidate .plain body then return "proxyCreate"
    if proxyCallCandidate false body then return "proxyCall"
    if proxyPrototypeCandidate body then return "proxyPrototype"
    guard (proxyOriginCandidate 0 body)
    return "proxyOrigin"
  | ["dataViewDetach"] =>
    if !headerOK header then none
    else if dataViewDetach body then some kind
    else if dataViewConstruct true body then some "dataViewConstructDetach"
    else if dataViewHelpers .detach body then some "dataViewHelpersDetach"
    else none
  | ["view",k] =>
    if !headerOK header then none
    else if k == "properties" && dataViewAccess true body then some "dataViewAccessProperties"
    else if k == "properties" && dataViewHelpers .property body then some "dataViewHelpersProperty"
    else if k == "constructors" && dataViewHelpers .isConstructor body then some "dataViewHelpers"
    else if k != "positive" then candidate k header body
    else if dataViewBrand body then some "dataViewBrand"
    else if dataViewRange body then some "dataViewRange"
    else if dataViewBytes body then some "dataViewBytes"
    else if dataViewResize body then some "dataViewResize"
    else if dataViewConstruct false body then some "dataViewConstruct"
    else if dataViewDirect body then some "dataViewDirect"
    else if dataViewAccess false body then some "dataViewAccess"
    else if dataViewShared body then some "dataViewShared"
    else if dataViewPrimitive body then some "dataViewPrimitive"
    else candidate k header body
  | ["yieldSpreadCompare"] =>
    if headerOK header && yieldSpreadCandidate true body then some kind
    else choosePattern "bindingCompare" "both" header body
  | ["classes",mode] => candidate "classes" header body mode
  | [k,"descriptor",mode] =>
    candidate k header body <|> descriptorCandidate mode (k == "properties") header body
  | _ => candidate kind header body

private def yieldDelegateCandidate (body : String) : Bool := Id.run do
  let .ok ts := YieldDelegate.lexAll body | return false
  let some p := YieldDelegate.parse ts | return false
  return p.check

private def generatorMethodCandidate (wanted : Destructuring.Write.Modes) (body : String) : Bool :=
  match GeneratorMethod.lexAll body with
  | .error _ => false
  | .ok ts =>
    match GeneratorMethod.parse ts with
    | some p => GeneratorMethod.check wanted p
    | none => false

private def chooseCore (kind header body : String) : Option String :=
  match kind.splitOn "/generator/" with
  | [other, mode] =>
    primary other header body <|> do
      guard (headerOK header)
      let wanted : Destructuring.Write.Modes ← match mode with
        | "both" => some .both
        | "strict" => some .strict
        | "sloppy" => some .sloppy
        | _ => none
      if mode == "both" && yieldDelegateCandidate body then return "yieldDelegate"
      if mode == "both" && yieldSpreadCandidate false body then return "yieldSpread"
      if mode == "both" && generatorControlCandidate body then return "generatorControl"
      guard (generatorMethodCandidate wanted body)
      return "generatorMethod"
  | _ => primary kind header body

private def choosePrimary (kind header body : String) : Option String :=
  match kind.splitOn "/generatorMeta/" with
  | [other, probe] =>
    chooseCore other header body <|> do
      guard (headerOK header)
      generatorMeta probe body
  | _ => chooseCore kind header body

private def enumerateCandidate (body : String) : Bool :=
  match Enumerate.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Enumerate.parse ts with
    | some p => p.check
    | none => false

private def intrinsicVerifyCandidate (body : String) : Bool :=
  match IntrinsicVerify.lexAll body with
  | .error _ => false
  | .ok ts =>
    match IntrinsicVerify.parse ts with
    | some p => p.check
    | none => false

private def intrinsicTypeCandidate (body : String) : Bool :=
  match IntrinsicType.lexAll body with
  | .error _ => false
  | .ok ts =>
    match IntrinsicType.parse ts with
    | some p => p.check
    | none => false

private def chooseExtra (kind header body : String) : Option String :=
  if kind.startsWith "intrinsicVerify/" then
    choosePrimary (kind.drop "intrinsicVerify/".length).toString header body <|> do
      guard (headerOK header && intrinsicVerifyCandidate body)
      return "intrinsicVerify"
  else if kind.startsWith "enumerate/" || kind.startsWith "enumerateCompare/" then do
    let profile :: rest := kind.splitOn "/" | none
    choosePrimary (String.intercalate "/" rest) header body <|> do
      guard (headerOK header && enumerateCandidate body)
      return profile
  else choosePrimary kind header body

private def choose (kind header body : String) : Option String :=
  if kind.startsWith "intrinsicType/" then
    chooseExtra (kind.drop "intrinsicType/".length).toString header body <|> do
      guard (headerOK header && intrinsicTypeCandidate body)
      return "intrinsicType"
  else chooseExtra kind header body

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
