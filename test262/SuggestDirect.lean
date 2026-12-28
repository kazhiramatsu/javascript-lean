import Test262TemporalDelta
import Test262TemporalRound
import Test262TemporalRecord
import Test262TemporalWrong
import Test262TemporalNumeric
import Test262TemporalCalendar
import Test262TemporalYear
import Test262TemporalMonth
import Test262TemporalEra
import Test262TemporalTypes
import Test262TemporalOptions
import Test262TemporalWall
import Test262TemporalLimits
import Test262TemporalOffset
import Test262ForOfResize
import Test262TemporalText
import Test262ArrayIteratorProperty
import Test262ArrayIteratorTag
import Test262ForOfAssign
import Test262IteratorLineage
import Test262IteratorProperty
import Test262IteratorBrand
import Test262ForOfValues
import Test262ForOfScope
import Test262ProtocolConstructor
import Test262ProtocolProperty
import Test262TemporalInvalid
import Test262ForOfArray
import Test262ForOfArguments
import Test262ForOfLive
import Test262ForOfTyped
import Test262ForOfSuspend
import Test262TemporalBrand
import Test262ForOfResult
import Test262ForOfClose
import Test262TemporalBuiltin
import Test262ForOfRead
import Test262TemporalSurfaceRead
import Test262TemporalGetter
import Test262TemporalNew
import Test262TemporalProperty
import Test262StringIteration
import Test262RegExpExecError
import Test262ForOfUsing
import Test262RegExpExecReuse
import Test262RegExpExecArguments
import Test262KeyedGroup
import Test262AsyncInterleaved
import Test262AsyncOptionalAwait
import Test262UsingOf
import Test262DateBrand
import Test262DateGetter
import Test262DateMutation
import Test262DateSetter
import Test262DateClip
import Test262DateFailure
import Test262DateValue
import Test262DateOrder
import Test262TemporalNow
import Test262TemporalZone
import Test262TemporalZoneWrong
import Test262TemporalOverride
import Test262TemporalRegion
import Test262TemporalSubclass
import Test262IntlProperty
import Test262IntlSurface
import Test262IntlGetter
import Lean.Data.Json

/- Closed discovery routes that do not fall back to the general selector.
The JavaScript driver partitions input and restores original source order.
No candidate decision is accepted as evidence by the kernel replay. -/
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def forOfCandidate {α β : Type} (d : ForOf.Profile α β) (body : String) : Bool :=
  match ForOf.lexAll body with
  | .error _ => false
  | .ok ts =>
    match d.read ts with
    | some p => d.check p
    | none => false

private def forOfResultCandidate (body : String) : Bool :=
  match ForOf.ResultAccess.lex body with
  | .error _ => false
  | .ok ts =>
    match ForOf.ResultAccess.read ts with
    | some p => ForOf.ResultAccess.check p
    | none => false

private def forOfLiveCandidate (body : String) : Bool :=
  match ForOf.Live.lex body with
  | .error _ => false
  | .ok ts =>
    match ForOf.Live.read ts with
    | some p => ForOf.Live.check p
    | none => false

private def forOfArgumentsCandidate (body : String) : Bool :=
  match ForOf.Arguments.lex body with
  | .error _ => false
  | .ok ts =>
    match ForOf.Arguments.read ts with
    | some p => ForOf.Arguments.check p
    | none => false

private def forOfArrayCandidate (body : String) : Bool :=
  match ForOf.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ForOf.Sparse.read ts with
    | some p => ForOf.Sparse.check p
    | none => false

private def forOfScopeCandidate (body : String) : Bool :=
  match ForOf.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ForOf.Lexical.read .both ts with
    | some p => ForOf.Lexical.check p
    | none => false

private def forOfScopeSloppyCandidate (body : String) : Bool :=
  match ForOf.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ForOf.Lexical.read .sloppy ts with
    | some p => ForOf.Lexical.check p
    | none => false

private def forOfScopeEvalCandidate (body : String) : Bool :=
  match ForOf.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ForOf.Lexical.read .eval ts with
    | some p => ForOf.Lexical.check p
    | none => false

private def forOfAssignCandidate (body : String) : Bool :=
  match ForOf.Target.lex body with
  | .error _ => false
  | .ok ts =>
    match ForOf.Target.read ts with
    | some p => ForOf.Target.check p
    | none => false

private def forOfResizeCandidate (body : String) : Bool :=
  match ForOf.Resize.lex body with
  | .error _ => false
  | .ok ts =>
    match ForOf.Resize.parse ts with
    | some p => ForOf.Resize.check p
    | none => false

private def forOfUsingDraftCandidate (body : String) : Bool :=
  match AsyncFromSync.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ForOf.Using.parse .ordinary ts with
    | some p => ForOf.Using.check .ordinary p
    | none => false

private def asyncForOfUsingDraftCandidate (body : String) : Bool :=
  match AsyncFromSync.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ForOf.Using.parse .asyncScript ts with
    | some p => ForOf.Using.check .asyncScript p
    | none => false

private def moduleAsyncForOfUsingDraftCandidate (body : String) : Bool :=
  match AsyncFromSync.lexAll body with
  | .error _ => false
  | .ok ts =>
    match ForOf.Using.parse .asyncModule ts with
    | some p => ForOf.Using.check .asyncModule p
    | none => false

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["forOfClose"] => do
    guard (headerOK header)
    guard (forOfCandidate ForOf.Close.profile body)
    return kind
  | ["forOfResult"] => do
    guard (headerOK header)
    guard (forOfResultCandidate body)
    return kind
  | ["forOfSuspend"] => do
    guard (headerOK header)
    guard (forOfCandidate ForOf.Suspend.profile body)
    return kind
  | ["forOfTyped"] => do
    guard (headerOK header)
    guard (forOfCandidate ForOf.Typed.profile body)
    return kind
  | ["forOfLive"] => do
    guard (headerOK header)
    guard (forOfLiveCandidate body)
    return kind
  | ["forOfArguments"] => do
    guard (headerOK header)
    guard (forOfArgumentsCandidate body)
    return kind
  | ["forOfArray"] => do
    guard (headerOK header)
    guard (forOfArrayCandidate body)
    return kind
  | ["forOfScope"] => do
    guard (headerOK header)
    guard (forOfScopeCandidate body)
    return kind
  | ["forOfScopeSloppy"] => do
    guard (headerOK header)
    guard (forOfScopeSloppyCandidate body)
    return kind
  | ["forOfScopeEval"] => do
    guard (headerOK header)
    guard (forOfScopeEvalCandidate body)
    return kind
  | ["forOfValues"] => do
    guard (headerOK header)
    guard (forOfCandidate ForOf.Sequence.profile body)
    return kind
  | ["forOfAssign"] => do
    guard (headerOK header)
    guard (forOfAssignCandidate body)
    return kind
  | ["forOfResize"] => do
    guard (headerOK header)
    guard (forOfResizeCandidate body)
    return kind
  | ["forOfUsingDraft"] => do
    guard (headerOK header && forOfUsingDraftCandidate body)
    return kind
  | ["asyncForOfUsingDraft"] => do
    guard (headerOK header && asyncForOfUsingDraftCandidate body)
    return kind
  | ["moduleAsyncForOfUsingDraft"] => do
    guard (headerOK header && moduleAsyncForOfUsingDraftCandidate body)
    return kind
  | ["forOfAbrupt"] => do
    guard (headerOK header)
    guard (forOfCandidate ForOf.abrupt body)
    return kind
  | ["temporalProperty"] => do
    guard (headerOK header)
    if let .ok ts := TemporalSurface.lexAll body then
      if let some p := TemporalSurface.parse ts then
        if TemporalSurface.check p then return "temporalSurface"
    let .ok ts := Source.lexAll body | none
    let p ← TemporalMetadata.parse ts
    guard (TemporalMetadata.check p)
    return kind
  | ["temporalConstructor"] => do
    guard (headerOK header)
    let .ok ts := Arrow.lexAll body | none
    let p ← TemporalNew.parse ts
    guard (TemporalNew.check p)
    return kind
  | ["temporalNow"] => do
    guard (headerOK header)
    let .ok ts := TemporalNow.lexAll body | none
    let p ← TemporalNow.parse ts
    guard (TemporalNow.check p)
    return kind
  | ["temporalZone"] => do
    guard (headerOK header)
    let .ok ts := TemporalZone.lexAll body | none
    let p ← TemporalZone.parse ts
    guard (TemporalZone.check p)
    return kind
  | ["temporalZoneWrong"] => do
    guard (headerOK header)
    let .ok ts := TemporalZoneWrong.lexAll body | none
    let p ← TemporalZoneWrong.parse ts
    guard (TemporalZoneWrong.check p)
    return kind
  | ["temporalOverride"] => do
    guard (headerOK header)
    let .ok ts := TemporalOverride.lexAll body | none
    let p ← TemporalOverride.parse ts
    guard (TemporalOverride.check p)
    return kind
  | ["temporalRegion"] => do
    guard (headerOK header)
    let .ok ts := TemporalRegion.lexAll body | none
    let p ← TemporalRegion.parse ts
    guard (TemporalRegion.check p)
    return kind
  | ["temporalSubclass"] => do
    guard (headerOK header)
    let .ok ts := TemporalSubclass.lexAll body | none
    let p ← TemporalSubclass.parse ts
    guard (TemporalSubclass.check p)
    return kind
  | ["intlSurface"] => do
    guard (headerOK header)
    let .ok ts := IntlSurface.lexAll body | none
    let p ← IntlSurface.parse ts
    guard (IntlSurface.check p)
    return kind
  | ["intlGetter"] => do
    guard (headerOK header)
    let .ok ts := IntlGetter.lexAll body | none
    let p ← IntlGetter.parse ts
    guard (IntlGetter.check p)
    return kind
  | ["intlProperty"] => do
    guard (headerOK header)
    if let .ok ts := IntlGetter.lexAll body then
      if let some p := IntlGetter.parse ts then
        if IntlGetter.check p then return "intlGetter"
    if let .ok ts := IntlSurface.lexAll body then
      if let some p := IntlSurface.parse ts then
        if IntlSurface.check p then return "intlSurface"
    let .ok ts := IntlProperty.lexAll body | none
    let p ← IntlProperty.parse ts
    guard (IntlProperty.check p)
    return kind
  | ["temporalGetter"] => do
    guard (headerOK header)
    let .ok ts := TemporalGetter.lexAll body | none
    let p ← TemporalGetter.parse ts
    guard (TemporalGetter.check p)
    return kind
  | ["temporalSurface"] => do
    guard (headerOK header)
    let .ok ts := TemporalSurface.lexAll body | none
    let p ← TemporalSurface.parse ts
    guard (TemporalSurface.check p)
    return kind
  | ["temporalBuiltin"] => do
    guard (headerOK header)
    let .ok ts := TemporalBuiltin.lexAll body | none
    let p ← TemporalBuiltin.parse ts
    guard (TemporalBuiltin.check p)
    return kind
  | ["protocolProperty"] => do
    guard (headerOK header)
    let .ok ts := ProtocolProperty.lexAll body | none
    let program ← ProtocolProperty.parse ts
    guard (ProtocolProperty.check program)
    return kind
  | ["protocolConstructor"] => do
    guard (headerOK header)
    let .ok ts := ProtocolConstructor.lexAll body | none
    let program ← ProtocolConstructor.parse ts
    guard (ProtocolConstructor.check program)
    return kind
  | ["usingLookaheadDraft"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← UsingOf.parse ts
    guard (UsingOf.bothModes p)
    return kind
  | ["dateBrand"] => do
    guard (headerOK header)
    let .ok ts := TemporalLex.lexAll body | none
    let p ← DateBrand.parse ts
    guard (DateBrand.check p)
    return kind
  | ["dateGetter"] => do
    guard (headerOK header)
    let .ok ts := TemporalLex.lexAll body | none
    let p ← DateGetter.parse ts
    guard (DateGetter.check p)
    return kind
  | ["dateMutation"] => do
    guard (headerOK header)
    let .ok ts := TemporalLex.lexAll body | none
    let p ← DateMutation.parse ts
    guard (DateMutation.check p)
    return kind
  | ["dateSetter"] => do
    guard (headerOK header)
    let .ok ts := TemporalLex.lexAll body | none
    let p ← DateSetter.parse ts
    guard (DateSetter.check p)
    return kind
  | ["dateClip"] => do
    guard (headerOK header)
    let .ok ts := DateWhole.lexAll body | none
    let p ← DateClip.parse ts
    guard (DateClip.check p)
    return kind
  | ["dateFailure"] => do
    guard (headerOK header)
    let .ok ts := TemporalLex.lexAll body | none
    let p ← DateFailure.parse ts
    guard (DateFailure.check p)
    return kind
  | ["dateValue"] => do
    guard (headerOK header)
    let .ok ts := TemporalLex.lexAll body | none
    let p ← DateValue.parse ts
    guard (DateValue.check p)
    return kind
  | ["dateOrder"] | ["dateOrderArray"] => do
    guard (headerOK header)
    let .ok ts := TemporalLex.lexAll body | none
    let p ← DateOrder.parse ts
    guard (p.goal.array == (kind == "dateOrderArray") && DateOrder.check p)
    return kind
  | ["asyncOptionalAwait"] => do
    guard (headerOK header)
    let .ok ts := Optional.lex body | none
    let p ← OptionalAwait.parse ts
    guard (OptionalAwait.check p)
    return kind
  | ["asyncInterleaved"] => do
    guard (headerOK header)
    let .ok ts := Interleaved.lex body | none
    let p ← Interleaved.parse ts
    guard (Interleaved.check p)
    return kind
  | ["keyedGroup"] | ["keyedGroupArray"] | ["keyedGroupStrict"] => do
    guard (headerOK header)
    let .ok ts := KeyedGroup.lexAll body | none
    let p ← KeyedGroup.parse ts
    guard (if kind == "keyedGroupStrict" then p.strictOnly
      else if kind == "keyedGroupArray" then p.helpers else p.both)
    return kind
  | ["iteratorBrand"] => do
    guard (headerOK header)
    if let .ok ts := StringIteration.lexAll body then
      if let some p := StringIteration.parse ts then
        if StringIteration.check p then return "stringIteration"
    if let .ok ts := RegExpExecError.lexAll body then
      if let some p := RegExpExecError.parse ts then
        if RegExpExecError.check p then return "regExpExecError"
    if let .ok ts := RegExpExecReuse.lexAll body then
      if let some p := RegExpExecReuse.parse ts then
        if RegExpExecReuse.check p then return "regExpExecReuse"
    if let .ok ts := RegExpExecArguments.lexAll body then
      if let some p := RegExpExecArguments.parse ts then
        if RegExpExecArguments.check p then return "regExpExecArguments"
    let .ok ts := IteratorBrand.lexAll body | none
    let program ← IteratorBrand.parse ts
    guard (IteratorBrand.check program)
    return kind
  | ["iteratorProperty"] => do
    guard (headerOK header)
    let .ok ts := IteratorProperty.lexAll body | none
    let program ← IteratorProperty.parse ts
    guard (IteratorProperty.check program)
    return kind
  | ["iteratorLineage"] => do
    guard (headerOK header)
    let .ok ts := IteratorLineage.lexAll body | none
    let program ← IteratorLineage.parse ts
    guard (IteratorLineage.check program)
    return kind
  | ["arrayIteratorTag"] => do
    guard (headerOK header)
    let .ok ts := ArrayIteratorTag.lexAll body | none
    let program ← ArrayIteratorTag.parse ts
    guard (ArrayIteratorTag.check program)
    return kind
  | ["arrayIteratorProperty"] => do
    guard (headerOK header)
    let .ok ts := ArrayIteratorProperty.lexAll body | none
    let program ← ArrayIteratorProperty.parse ts
    guard (ArrayIteratorProperty.check program)
    return kind
  | ["temporalBrand"] => do
    guard (headerOK header)
    let .ok ts := TemporalLex.lexAll body | none
    let p ← TemporalBrand.parse ts
    guard (TemporalBrand.check p)
    return kind
  | ["temporalInvalid"] => do
    guard (headerOK header)
    let .ok ts := TemporalInvalid.lexAll body | none
    let p ← TemporalInvalid.parse ts
    guard (TemporalInvalid.check p)
    return kind
  | ["temporalText"] => do
    guard (headerOK header)
    let .ok ts := TemporalText.lexAll body | none
    let p ← TemporalText.parse ts
    guard (TemporalText.check false p)
    return kind
  | ["temporalTextHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalText.lexAll body | none
    let p ← TemporalText.parse ts
    guard (TemporalText.check true p)
    return kind
  | ["temporalOffset"] => do
    guard (headerOK header)
    let .ok ts := TemporalOffset.lexAll body | none
    let p ← TemporalOffset.parse ts
    guard (TemporalOffset.check false p)
    return kind
  | ["temporalOffsetHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalOffset.lexAll body | none
    let p ← TemporalOffset.parse ts
    guard (TemporalOffset.check true p)
    return kind
  | ["temporalLimits"] => do
    guard (headerOK header)
    let .ok ts := TemporalLimits.lexAll body | none
    let p ← TemporalLimits.parse ts
    guard (TemporalLimits.check p)
    return kind
  | ["temporalWall"] => do
    guard (headerOK header)
    let .ok ts := TemporalWall.lexAll body | none
    let p ← TemporalWall.parse ts
    guard (TemporalWall.check p)
    return kind
  | ["temporalOptions"] => do
    guard (headerOK header)
    let .ok ts := TemporalOptions.lexAll body | none
    let p ← TemporalOptions.parse ts
    guard (TemporalOptions.check p)
    return kind
  | ["temporalTypes"] => do
    guard (headerOK header)
    let .ok ts := TemporalTypes.lexAll body | none
    let p ← TemporalTypes.parse ts
    guard (TemporalTypes.check p)
    return kind
  | ["temporalInfinity"] => do
    guard (headerOK header)
    let .ok ts := TemporalInfinity.lexAll body | none
    let p ← TemporalInfinity.parse ts
    guard (TemporalInfinity.check p)
    return kind
  | ["temporalEra"] => do
    guard (headerOK header)
    let .ok ts := TemporalEra.lexAll body | none
    let p ← TemporalEra.parse ts
    guard (TemporalEra.check p)
    return kind
  | ["temporalMonth"] => do
    guard (headerOK header)
    let .ok ts := TemporalMonth.lexAll body | none
    let p ← TemporalMonth.parse ts
    guard (TemporalMonth.check p)
    return kind
  | ["temporalYear"] => do
    guard (headerOK header)
    let .ok ts := TemporalYear.lexAll body | none
    let p ← TemporalYear.parse ts
    guard (TemporalYear.check p)
    return kind
  | ["temporalCalendar"] => do
    guard (headerOK header)
    let .ok ts := TemporalCalendar.lexAll body | none
    let p ← TemporalCalendar.parse ts
    guard (TemporalCalendar.check p)
    return kind
  | ["temporalNumeric"] => do
    guard (headerOK header)
    let .ok ts := TemporalNumeric.lexAll body | none
    let p ← TemporalNumeric.parse ts
    guard (TemporalNumeric.check p)
    return kind
  | ["temporalWrong"] => do
    guard (headerOK header)
    let .ok ts := TemporalWrong.lexAll body | none
    let p ← TemporalWrong.parse ts
    guard (TemporalWrong.check p)
    return kind
  | ["temporalRecord"] => do
    guard (headerOK header)
    let .ok ts := TemporalRecord.lexAll body | none
    let p ← TemporalRecord.parse ts
    guard (TemporalRecord.check false p)
    return kind
  | ["temporalRecordHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalRecord.lexAll body | none
    let p ← TemporalRecord.parse ts
    guard (TemporalRecord.check true p)
    return kind
  | ["temporalRound"] => do
    guard (headerOK header)
    let .ok ts := TemporalRound.lexAll body | none
    let p ← TemporalRound.parse ts
    guard (TemporalRound.check false p)
    return kind
  | ["temporalRoundHelper"] => do
    guard (headerOK header)
    let .ok ts := TemporalRound.lexAll body | none
    let p ← TemporalRound.parse ts
    guard (TemporalRound.check true p)
    return kind
  | ["temporalDelta"] => do
    guard (headerOK header)
    let .ok ts := TemporalDelta.lexAll body | none
    let p ← TemporalDelta.parse ts
    guard (TemporalDelta.check p)
    return kind
  | _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.arr #[.str id, .str kind, .str header, .str body]) := Lean.Json.parse line
      | throw (IO.userError "invalid input")
    if let some profile := choose kind header body then
      IO.println (Lean.Json.arr #[.str profile, .str id]).compress
