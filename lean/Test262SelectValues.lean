import Test262Positive
import Test262ClassBindings
import Test262ComputedAbrupt
import Test262Computed
import Test262ComputedYield
import Test262ComputedDecimal
import Test262ArgumentCalls
import Test262ArgumentEscape
import Test262AsyncParamThrow
import Test262AsyncReentry
import Test262AsyncMeta
import Test262ObjectDefaults
import Test262ParameterScope
import Test262ClassForbidden
import Test262FunctionForbidden
import Test262ClassPrivateEval
import Test262Defaults
import Test262GeneratorMeta
import Test262Binary
import Test262LongLiteral
import Test262OperatorTables

/-! Candidate discovery only. These parsers are shared by the small
driver and the fallback for composite tags. No proof depends on a hit. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values
namespace JsProof.Discovery

def positive (body : String) : Bool := Id.run do
  let .ok ts := Lex.lexAll body | return false
  let some ss := Positive.parse ts | return false
  return !ss.isEmpty && ss.all Positive.Statement.check

def classBindingsCandidate (body : String) : Bool :=
  match ClassBindings.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ClassBindings.parse ts with
    | some p => p.check
    | none => false

def computedAbruptCandidate (body : String) : Bool :=
  match Classes.KeyAbrupt.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.KeyAbrupt.parse ts with
    | some p => p.check
    | none => false

def classComputedCandidate (body : String) : Bool :=
  match Classes.WithComputed.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.WithComputed.parse ts with
    | some p => !p.statements.isEmpty && p.check
    | none => false

def computedYieldCandidate (body : String) : Bool :=
  match Classes.YieldKeys.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.YieldKeys.parse ts with
    | some p => p.check
    | none => false

def computedDecimalCandidate (body : String) : Bool :=
  match Classes.DecimalKeys.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.DecimalKeys.parse ts with
    | some p => p.check
    | none => false

def argumentCalls (body : String) : Bool := Id.run do
  let .ok ts := ArgumentCalls.lexAll body | return false
  let some p := ArgumentCalls.parse ts | return false
  return p.check false

def argumentEscape (body : String) : Bool := Id.run do
  let .ok ts := ArgumentEscape.lexAll body | return false
  let some p := ArgumentEscape.parse ts | return false
  return ArgumentEscape.check p

def generatorParamThrow (body : String) : Bool := Id.run do
  let .ok ts := AsyncParamThrow.lexAll body | return false
  let some p := AsyncParamThrow.parse ts | return false
  return p.check

def asyncReentryCandidate (body : String) : Bool :=
  match AsyncReentry.lexAll body with
  | .error _ => false
  | .ok ts =>
    match AsyncReentry.parse ts with
    | some p => AsyncReentry.checkFor false p
    | none => false

def asyncMetaCandidate (policy : AsyncMeta.Policy) (body : String) : Bool :=
  match AsyncMeta.lexAll body with
  | .error _ => false
  | .ok ts =>
    match AsyncMeta.parse ts with
    | some p => AsyncMeta.check p policy
    | none => false

def objectDefaultsCandidate (body : String) : Bool :=
  match ObjectDefaults.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ObjectDefaults.parse ts with
    | some p => p.check
    | none => false

def parameterScopeCandidate (body : String) : Bool :=
  match ParameterScope.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ParameterScope.parse ts with
    | some p => p.check
    | none => false

def classForbiddenCandidate (body : String) : Bool :=
  match Classes.Restricted.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.Restricted.parse ts with
    | some p => p.check
    | none => false

def functionForbiddenCandidate (body : String) : Bool :=
  match FunctionRestricted.lexAll body with
  | .error _ => false
  | .ok ts =>
    match FunctionRestricted.parse ts with
    | some p => p.check
    | none => false

def classPrivateEvalCandidate (body : String) : Bool :=
  match Classes.PrivateEval.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.PrivateEval.parse ts with
    | some p => p.check
    | none => false

def defaultsCandidate (body : String) : Bool :=
  match Defaults.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Defaults.parse ts with
    | some p => p.check
    | none => false

def generatorMetaCandidate (helper : GeneratorMeta.Helpers) (body : String) : Bool :=
  match GeneratorMeta.lexAll body with
  | .error _ => false
  | .ok ts =>
    match GeneratorMeta.parse ts with
    | some p => p.check helper
    | none => false

def generatorMeta (kind body : String) : Option String := do
  let (helper, profile) ← match kind with
    | "positive" => some (GeneratorMeta.Helpers.plain, "generatorMeta")
    | "properties" => some (.property, "generatorMetaProperty")
    | "constructors" => some (.ctor, "generatorMetaConstructor")
    | _ => none
  guard (generatorMetaCandidate helper body)
  return profile

def repeatedLiteral (body : String) (p : BinaryScript.Program) : Bool := Id.run do
  let [.declare x (some (.literal (.primitive (.text _)))),
       .rejectIf (.binary (.equal true true) (.name y) (.literal (.primitive (.text _)))) _] := p
    | return false
  let _ :: a :: _ :: b :: _ :: _ := body.splitOn "'" | return false
  return x == y && a == b && !a.isEmpty && (JsProof.bytes a).all BinaryScript.LongLiteral.plainByte

def selectBase (kind header body : String) : Option String :=
  match kind with
  | "positive" =>
    if !headerOK header then none
    else if positive body then some kind
    else if classBindingsCandidate body then some "classBindings"
    else if computedAbruptCandidate body then some "computedAbrupt"
    else none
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
  | "argumentCalls" => if headerOK header && argumentCalls body then some kind else none
  | _ => none

def selectOperator (tag header body : String) : Option String := do
  guard (headerOK header)
  guard (tag == "binary" || tag == "binarySloppy")
  let .ok ts := BinaryScript.lexAll body | none
  if tag == "binary" then
    if let some table := OperatorTable.parse ts then
      guard (OperatorTable.check table)
      return "operatorTables"
  let p ← BinaryScript.parse false ts
  guard (BinaryScript.check false p)
  if tag == "binary" then
    let q ← BinaryScript.parse true ts
    guard (BinaryScript.check true q)
    if p.any (fun st => st matches .hoisted ..) then
      return if body.utf8ByteSize > 5000 then "operatorSequence" else "binaryEffects"
  return tag

def selectBinary (tag header body : String) : Option String := do
  guard (headerOK header)
  let .ok ts := BinaryScript.lexAll body | none
  let p ← BinaryScript.parse false ts
  guard (BinaryScript.check false p)
  let q ← BinaryScript.parse true ts
  guard (BinaryScript.check true q)
  if body.utf8ByteSize > 5000 then
    if repeatedLiteral body p then return "longLiteral"
    return "operatorSequence"
  return tag

def selectAsyncMeta (tag body : String) : Option String := do
  if tag == "generatorSyncPromise" && asyncReentryCandidate body then return tag
  let helpers := tag == "generatorAsyncMetaProperty"
  if asyncMetaCandidate ⟨helpers,false⟩ body then
    return if helpers then "generatorAsyncMetaProperty" else "generatorAsyncMeta"
  guard (asyncMetaCandidate ⟨helpers,true⟩ body)
  return if helpers then "generatorAsyncMetaDynamicProperty" else "generatorAsyncMetaDynamic"

def selectMeta (kind profile header body : String) : Option String :=
  selectBase kind header body <|> do
    guard (headerOK header)
    generatorMeta profile body

def values (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["binary",k] => selectBase k header body <|> selectOperator "binary" header body
  | ["binarySloppy",k] => selectBase k header body <|> selectOperator "binarySloppy" header body
  | ["valueScripts",k] => selectBase k header body <|> selectBinary "valueScripts" header body
  | [k,"generatorMeta",profile] => selectMeta k profile header body
  | ["generatorSyncPromise",k,"generatorMeta",profile] =>
    selectMeta k profile header body <|> do
      guard (headerOK header)
      selectAsyncMeta "generatorSyncPromise" body
  | _ => selectBase kind header body

end JsProof.Discovery
