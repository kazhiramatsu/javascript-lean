import Test262TemporalDelta
import Test262TemporalRound
import Test262TemporalRecord
import Test262TemporalWrong
import Test262TemporalNumeric
import Test262TemporalCalendar
import Test262TemporalEra
import Test262TemporalTypes
import Test262TemporalOptions
import Test262TemporalWall
import Test262TemporalLimits
import Test262TemporalOffset
import Test262ForOfResize
import Test262RegExpWordFallback
import Test262TemporalText
import Test262RegExpWordIterator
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
import Test262RegExpMatchReject
import Test262KeyedGroup
import Test262AsyncInterleaved
import Test262RegExpMatchError
import Test262RegExpMatchPoison
import Test262AsyncOptionalAwait
import Test262RegExpMatchIterator
import Test262UsingOf
import Test262RegExpMatchSnapshot
import Test262OptionalLoop
import Test262RegExpMatchOrder
import Test262ForInOrder
import Test262RegExpCursor
import Test262RegExpCount
import Test262ForInScope
import Test262RegExpArray
import Test262RegExpCompare
import Test262ForInHead
import Test262ForInReturn
import Test262RegExpBorrow
import Test262ForInGuard
import Test262RegExpCollect
import Test262RegExpOffset
import Test262ForInEval
import Test262RegExpArrayTail
import Test262RegExpThrow
import Test262ForInAccumulate
import Test262RegExpQuery
import Test262RegExpCustom
import Test262ClassicFor
import Test262RegExpMatches
import Test262RegExpNamed
import Test262ClassicForLabel
import Test262RegExpItems
import Test262ClassicForTrap
import Test262RegExpAttributes
import Test262ClassicForDeep
import Test262RegExpZero
import Test262RegExpInvocation
import Test262ClassicForUpdate
import Test262RegExpGlobal
import Test262ClassicForEmpty
import Test262RegExpFlagError
import Test262ClassicForInEval
import Test262ClassicForCells
import Test262RegExpSubstitution
import Test262ClassicForCellsEval
import Test262ClassicForCount
import Test262RegExpGlobalPrint
import Test262RegExpReplaceState
import Test262RegExpResult
import Test262ClassicForContinue
import Test262ClassicForLet
import Test262RegExpSeries
import Test262RegExpCallback
import Test262WhileGuard
import Test262RegExpArguments
import Test262WhileAbrupt
import Test262RegExpThis
import Test262RegExpGroups
import Test262WhileLabel
import Test262RegExpHint
import Test262WhileEval
import Test262RegExpParts
import Test262ThrowValue
import Test262RegExpSplitEarly
import Test262RegExpSplitSpecies
import Test262TryLoop
import Test262RegExpSplitCapture
import Test262TryFinally
import Test262DateBrand
import Test262ThrowAlias
import Test262RegExpSplitDynamic
import Test262DateGetter
import Test262ThrowArray
import Test262RegExpSplitClamp
import Test262TryForIn
import Test262RegExpSplitForeign
import Test262TryFunction
import Test262DateMutation
import Test262RegExpUnicodeSplit
import Test262DateSetter
import Test262RegExpUnicodeMatch
import Test262RegExpUnicodeExec
import Test262TryBindings
import Test262TryScope
import Test262TryScopeEval
import Test262DateClip
import Test262TryCatch
import Test262RegExpUnicodeFlag
import Test262ThrowCall
import Test262DateFailure
import Test262TryReceiver
import Test262TryDelete
import Test262DateValue
import Test262TryWith
import Test262TryErrors
import Test262RegExpLiteral
import Test262TryCompletion
import Test262RegExpContext
import Test262TrySwitch
import Test262DateOrder
import Test262SwitchMatch
import Test262RegExpInvalid
import Test262TryInteger
import Test262RegExpModifier
import Test262RegExpModeError
import Test262RegExpCopy
import Test262RegExpSource
import Test262RegExpIdentity
import Test262StaticArrow
import Test262StaticArrowUsing
import Test262SwitchScope
import Test262SwitchScopeEval
import Test262IfChoice
import Test262IfChoiceEval
import Test262RegExpCoercion
import Test262LetLine
import Test262RegExpBuilt
import Test262RegExpKind
import Test262LabelAwait
import Test262LabelYield
import Test262LabelBreak
import Test262JumpCatch
import Test262RegExpModifierParts
import Test262JumpLine
import Test262RegExpGuard
import Test262JumpSum
import Test262JumpEval
import Test262RegExpEscape
import Test262RegExpEscapeParts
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
  | ["regExpQuery"] => do
    guard (headerOK header)
    if let .ok ts := RegExpUnicodeMatch.lexAll body then
      if let some p := RegExpUnicodeMatch.parse ts then
        if RegExpUnicodeMatch.check p then return "regExpUnicodeMatch"
    if let .ok ts := RegExpCustom.lexAll body then
      if let some p := RegExpCustom.parse ts then
        if RegExpCustom.check p then return "regExpCustom"
    let .ok ts := RegExpQuery.lexAll body | none
    let p ← RegExpQuery.parse ts
    guard (RegExpQuery.check p)
    return kind
  | ["regExpMatches"] => do
    guard (headerOK header)
    if let .ok ts := RegExpUnicodeFlag.lexAll body then
      if let some p := RegExpUnicodeFlag.parse ts then
        if RegExpUnicodeFlag.check p then return "regExpUnicodeFlag"
    if let .ok ts := RegExpUnicodeMatch.lexAll body then
      if let some p := RegExpUnicodeMatch.parse ts then
        if RegExpUnicodeMatch.check p then return "regExpUnicodeMatch"
    if let .ok ts := RegExpNamed.lexAll body then
      if let some p := RegExpNamed.parse ts then
        if RegExpNamed.check p then return "regExpNamed"
    if let .ok ts := RegExpItems.lexAll body then
      if let some p := RegExpItems.parse ts then
        if RegExpItems.check p then return "regExpItems"
    if let .ok ts := RegExpAttributes.lexAll body then
      if let some p := RegExpAttributes.parse ts then
        if RegExpAttributes.check p then return "regExpAttributes"
    if let .ok ts := RegExpZero.lexAll body then
      if let some p := RegExpZero.parse ts then
        if RegExpZero.check p then return "regExpZero"
    if let .ok ts := RegExpInvocation.lexAll body then
      if let some p := RegExpInvocation.parse ts then
        if RegExpInvocation.check p then return "regExpInvocation"
    if let .ok ts := RegExpGlobal.lexAll body then
      if let some p := RegExpGlobal.parse ts then
        if RegExpGlobal.check p then return "regExpGlobal"
    if let .ok ts := RegExpFlagError.lexAll body then
      if let some p := RegExpFlagError.parse ts then
        if RegExpFlagError.check p then return "regExpFlagError"
    let .ok ts := RegExpMatches.lexAll body | none
    let p ← RegExpMatches.parse ts
    guard (RegExpMatches.check p)
    return kind
  | ["regExpThisStrict"] => do
    guard (headerOK header)
    let .ok ts := RegExpThis.lexAll body | none
    let p ← RegExpThis.parse ts
    guard (RegExpThis.check true p)
    return kind
  | ["regExpThisSloppy"] => do
    guard (headerOK header)
    let .ok ts := RegExpThis.lexAll body | none
    let p ← RegExpThis.parse ts
    guard (RegExpThis.check false p)
    return kind
  | ["regExpInvocation"] => do
    guard (headerOK header)
    if let .ok ts := RegExpUnicodeFlag.lexAll body then
      if let some p := RegExpUnicodeFlag.parse ts then
        if RegExpUnicodeFlag.check p then return "regExpUnicodeFlag"
    if let .ok ts := RegExpUnicodeMatch.lexAll body then
      if let some p := RegExpUnicodeMatch.parse ts then
        if RegExpUnicodeMatch.check p then return "regExpUnicodeMatch"
    if let .ok ts := RegExpFlagError.lexAll body then
      if let some p := RegExpFlagError.parse ts then
        if RegExpFlagError.check p then return "regExpFlagError"
    if let .ok ts := RegExpSubstitution.lexAll body then
      if let some p := RegExpSubstitution.parse ts then
        if RegExpSubstitution.check p then return "regExpSubstitution"
    if let .ok ts := RegExpGlobalPrint.lexAll body then
      if let some p := RegExpGlobalPrint.parse ts then
        if RegExpGlobalPrint.check p then return "regExpGlobalPrint"
    if let .ok ts := RegExpReplaceState.lexAll body then
      if let some p := RegExpReplaceState.parse ts then
        if RegExpReplaceState.check p then return "regExpReplaceState"
    if let .ok ts := RegExpResult.lexAll body then
      if let some p := RegExpResult.parse ts then
        if RegExpResult.check p then return "regExpResult"
    if let .ok ts := RegExpSeries.lexAll body then
      if let some p := RegExpSeries.parse ts then
        if RegExpSeries.check p then return "regExpSeries"
    if let .ok ts := RegExpCallback.lexAll body then
      if let some p := RegExpCallback.parse ts then
        if RegExpCallback.check p then return "regExpCallback"
    if let .ok ts := RegExpArguments.lexAll body then
      if let some p := RegExpArguments.parse ts then
        if RegExpArguments.check p then return "regExpArguments"
    if let .ok ts := RegExpGroups.lexAll body then
      if let some p := RegExpGroups.parse ts then
        if RegExpGroups.check p then return "regExpGroups"
    if let .ok ts := RegExpHint.lexAll body then
      if let some p := RegExpHint.parse ts then
        if RegExpHint.check p then return "regExpHint"
    let .ok ts := RegExpInvocation.lexAll body | none
    let p ← RegExpInvocation.parse ts
    guard (RegExpInvocation.check p)
    return kind
  | ["regExpSplitForeign"] => do
    guard (headerOK header)
    let .ok ts := RegExpSplitForeign.lexAll body | none
    let p ← RegExpSplitForeign.parse ts
    guard (RegExpSplitForeign.check p)
    return kind
  | ["regExpParts"] => do
    guard (headerOK header)
    if let .ok ts := RegExpSplitEarly.lexAll body then
      if let some p := RegExpSplitEarly.parse ts then
        if RegExpSplitEarly.check p then return "regExpSplitEarly"
    if let .ok ts := RegExpSplitSpecies.lexAll body then
      if let some p := RegExpSplitSpecies.parse ts then
        if RegExpSplitSpecies.check p then return "regExpSplitSpecies"
    if let .ok ts := RegExpSplitCapture.lexAll body then
      if let some p := RegExpSplitCapture.parse ts then
        if RegExpSplitCapture.check p then return "regExpSplitCapture"
    if let .ok ts := RegExpSplitDynamic.lexAll body then
      if let some p := RegExpSplitDynamic.parse ts then
        if RegExpSplitDynamic.check p then return "regExpSplitDynamic"
    if let .ok ts := RegExpSplitClamp.lexAll body then
      if let some p := RegExpSplitClamp.parse ts then
        if RegExpSplitClamp.check p then return "regExpSplitClamp"
    if let .ok ts := RegExpUnicodeSplit.lexAll body then
      if let some p := RegExpUnicodeSplit.parse ts then
        if RegExpUnicodeSplit.check p then return "regExpUnicodeSplit"
    let .ok ts := RegExpParts.lexAll body | none
    let p ← RegExpParts.parse ts
    guard (RegExpParts.check p)
    return kind
  | ["regExpEscape"] => do
    guard (headerOK header)
    let .ok ts := RegExpEscape.lexAll body | none
    let p ← RegExpEscape.parse ts
    guard (RegExpEscape.check p)
    return if body.utf8ByteSize > 4096 then "regExpEscapeParts" else kind
  | ["regExpCursor"] => do
    guard (headerOK header)
    if let .ok ts := RegExpGuard.lexAll body then
      if let some p := RegExpGuard.parse ts then
        if RegExpGuard.check p then return "regExpGuard"
    if let .ok ts := RegExpKind.lexAll body then
      if let some p := RegExpKind.parse ts then
        if RegExpKind.check p then return "regExpKind"
    if let .ok ts := RegExpBuilt.lexAll body then
      if let some p := RegExpBuilt.parse ts then
        if RegExpBuilt.check p then return "regExpBuilt"
    if let .ok ts := RegExpCoercion.lexAll body then
      if let some p := RegExpCoercion.parse ts then
        if RegExpCoercion.check p then return "regExpCoercion"
    if let .ok ts := RegExpInvalid.lexAll body then
      if let some p := RegExpInvalid.parse ts then
        if RegExpInvalid.check p then return "regExpInvalid"
    if let .ok ts := RegExpUnicodeExec.lexAll body then
      if let some p := RegExpUnicodeExec.parse ts then
        if RegExpUnicodeExec.check p then return "regExpUnicodeExec"
    if let .ok ts := RegExpCount.lexAll body then
      if let some p := RegExpCount.parse ts then
        if RegExpCount.check p then return "regExpCount"
    if let .ok ts := RegExpArray.lexAll body then
      if let some p := RegExpArray.parse ts then
        if RegExpArray.check p then return "regExpArray"
    if let .ok ts := RegExpCompare.lexAll body then
      if let some p := RegExpCompare.parse ts then
        if RegExpCompare.check p then return "regExpCompare"
    if let .ok ts := RegExpBorrow.lexAll body then
      if let some p := RegExpBorrow.parse ts then
        if RegExpBorrow.check p then return "regExpBorrow"
    if let .ok ts := RegExpCollect.lexAll body then
      if let some p := RegExpCollect.parse ts then
        if RegExpCollect.check p then return "regExpCollect"
    if let .ok ts := RegExpOffset.lexAll body then
      if let some p := RegExpOffset.parse ts then
        if RegExpOffset.check p then return "regExpOffset"
    if let .ok ts := RegExpArrayTail.lexAll body then
      if let some p := RegExpArrayTail.parse ts then
        if RegExpArrayTail.check p then return "regExpArrayTail"
    if let .ok ts := RegExpThrow.lexAll body then
      if let some p := RegExpThrow.parse ts then
        if RegExpThrow.check p then return "regExpThrow"
    if let .ok ts := RegExpCursor.lexAll body then
      if let some p := RegExpCursor.parse ts then
        if RegExpCursor.check p then return kind
    if let .ok ts := RegExpContext.lexAll body then
      if let some p := RegExpContext.parse ts then
        if RegExpContext.check p then return "regExpContext"
    if let .ok ts := RegExpLiteral.lexAll body then
      if let some p := RegExpLiteral.parse ts then
        if RegExpLiteral.check p then return "regExpLiteral"
    if let .ok ts := RegExpIdentity.lexAll body then
      if let some p := RegExpIdentity.parse ts then
        if RegExpIdentity.check p then return "regExpIdentity"
    if let .ok ts := RegExpSource.lexAll body then
      if let some p := RegExpSource.parse ts then
        if RegExpSource.check p then return "regExpSource"
    if let .ok ts := RegExpCopy.lexAll body then
      if let some p := RegExpCopy.parse ts then
        if RegExpCopy.check p then return "regExpCopy"
    if let .ok ts := RegExpModeError.lexAll body then
      if let some p := RegExpModeError.parse ts then
        if RegExpModeError.check p then return "regExpModeError"
    if let .ok ts := RegExpModifier.lexAll body then
      if let some p := RegExpModifier.parse ts then
        if RegExpModifier.check p then
          return if body.utf8ByteSize > 4096 then "regExpModifierParts" else "regExpModifier"
    none
  | ["regExpMatchIterator"] => do
    guard (headerOK header)
    if let .ok ts := RegExpMatchSnapshot.lexAll body then
      if let some p := RegExpMatchSnapshot.parse ts then
        if RegExpMatchSnapshot.check p then return "regExpMatchSnapshot"
    let .ok ts := RegExpMatchIterator.lexAll body | none
    let p ← RegExpMatchIterator.parse ts
    guard (RegExpMatchIterator.check p)
    return kind
  | ["regExpMatchReject"] => do
    guard (headerOK header)
    if let .ok ts := RegExpMatchError.lexAll body then
      if let some p := RegExpMatchError.parse ts then
        if RegExpMatchError.check p then return "regExpMatchError"
    if let .ok ts := RegExpMatchPoison.lexAll body then
      if let some p := RegExpMatchPoison.parse ts then
        if RegExpMatchPoison.check p then return "regExpMatchPoison"
    if let .ok ts := RegExpMatchOrder.lexAll body then
      if let some p := RegExpMatchOrder.parse ts then
        if RegExpMatchOrder.check p then return "regExpMatchOrder"
    let .ok ts := RegExpMatchReject.lexAll body | none
    let p ← RegExpMatchReject.parse ts
    guard (RegExpMatchReject.check p)
    return kind
  | ["usingLookaheadDraft"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← UsingOf.parse ts
    guard (UsingOf.bothModes p)
    return kind
  | ["optionalLoop"] => do
    guard (headerOK header)
    let .ok ts := Optional.lex body | none
    let p ← OptionalLoop.parse ts
    guard (OptionalLoop.check p)
    return kind
  | ["forInScope"] => do
    guard (headerOK header)
    let .ok ts := ForInScope.lex body | none
    let p ← ForInScope.read .both ts
    guard (ForInScope.check p)
    return kind
  | ["forInScopeEval"] => do
    guard (headerOK header)
    let .ok ts := ForInScope.lex body | none
    let p ← ForInScope.read .eval ts
    guard (ForInScope.check p)
    return kind
  | ["forInHead"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← ForInHead.read .both ts
    guard (ForInHead.check p)
    return kind
  | ["forInHeadSloppy"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← ForInHead.read .sloppy ts
    guard (ForInHead.check p)
    return kind
  | ["classicForDeep"] => do
    guard (headerOK header)
    let .ok ts := ClassicForLabel.lex body | none
    let p ← ClassicForDeep.read .both ts
    guard (ClassicForDeep.check p)
    return kind
  | ["classicForDeepSloppy"] => do
    guard (headerOK header)
    let .ok ts := ClassicForLabel.lex body | none
    let p ← ClassicForDeep.read .sloppy ts
    guard (ClassicForDeep.check p)
    return kind
  | ["classicForEmpty"] => do
    guard (headerOK header)
    let .ok ts := ClassicForEmpty.lex body | none
    let p ← ClassicForEmpty.read .direct ts
    guard (ClassicForEmpty.check p)
    return kind
  | ["classicForEval"] => do
    guard (headerOK header)
    let .ok ts := ClassicForEmpty.lex body | none
    let p ← ClassicForEmpty.read .nested ts
    guard (ClassicForEmpty.check p)
    return kind
  | ["forInOrder"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← ForInOrder.parse ts
    guard (ForInOrder.check p)
    return kind
  | ["forInReturn"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← ForInReturn.parse ts
    guard (ForInReturn.check p)
    return kind
  | ["forInGuard"] => do
    guard (headerOK header)
    let .ok ts := ForInGuard.lex body | none
    let p ← ForInGuard.parse ts
    guard (ForInGuard.check p)
    return kind
  | ["forInEval"] => do
    guard (headerOK header)
    let .ok ts := ForInEval.lex body | none
    let p ← ForInEval.parse ts
    guard (ForInEval.check p)
    return kind
  | ["forInAccumulate"] => do
    guard (headerOK header)
    let .ok ts := ForInAccumulate.lex body | none
    let p ← ForInAccumulate.parse ts
    guard (ForInAccumulate.check p)
    return kind
  | ["classicFor"] => do
    guard (headerOK header)
    let .ok ts := AsyncFromSync.lexAll body | none
    let p ← ClassicFor.parse ts
    guard (ClassicFor.check p)
    return kind
  | ["classicForLabel"] => do
    guard (headerOK header)
    let .ok ts := ClassicForLabel.lex body | none
    let p ← ClassicForLabel.parse ts
    guard (ClassicForLabel.check p)
    return kind
  | ["classicForTrap"] => do
    guard (headerOK header)
    let .ok ts := ClassicForLabel.lex body | none
    let p ← ClassicForTrap.parse ts
    guard (ClassicForTrap.check p)
    return kind
  | ["classicForUpdate"] => do
    guard (headerOK header)
    let .ok ts := ClassicForUpdate.lex body | none
    let p ← ClassicForUpdate.parse ts
    guard (ClassicForUpdate.check p)
    return kind
  | ["classicForInEval"] => do
    guard (headerOK header)
    let .ok ts := ClassicForInEval.lex body | none
    let p ← ClassicForInEval.parse ts
    guard (ClassicForInEval.check p)
    return kind
  | ["classicForCells"] => do
    guard (headerOK header)
    let .ok ts := ClassicForCells.lex body | none
    let p ← ClassicForCells.parse ts
    guard (ClassicForCells.check p)
    return kind
  | ["classicForCellsEval"] => do
    guard (headerOK header)
    let .ok ts := ClassicForCellsEval.lex body | none
    let p ← ClassicForCellsEval.parse ts
    guard (ClassicForCellsEval.check p)
    return kind
  | ["classicForCount"] => do
    guard (headerOK header)
    let .ok ts := ClassicForCount.lex body | none
    let p ← ClassicForCount.parse ts
    guard (ClassicForCount.check p)
    return kind
  | ["classicForContinue"] => do
    guard (headerOK header)
    let .ok ts := ClassicForContinue.lex body | none
    let p ← ClassicForContinue.parse ts
    guard (ClassicForContinue.check p)
    return kind
  | ["classicForLet"] => do
    guard (headerOK header)
    let .ok ts := ClassicForLet.lex body | none
    let p ← ClassicForLet.parse ts
    guard (ClassicForLet.check p)
    return kind
  | ["whileGuard"] => do
    guard (headerOK header)
    let .ok ts := WhileGuard.lex body | none
    let p ← WhileGuard.parse ts
    guard (WhileGuard.check p)
    return kind
  | ["whileAbrupt"] => do
    guard (headerOK header)
    let .ok ts := WhileAbrupt.lex body | none
    let p ← WhileAbrupt.parse ts
    guard (WhileAbrupt.check p)
    return kind
  | ["whileLabel"] => do
    guard (headerOK header)
    let .ok ts := WhileLabel.lex body | none
    let p ← WhileLabel.parse ts
    guard (WhileLabel.check p)
    return kind
  | ["whileEval"] => do
    guard (headerOK header)
    let .ok ts := WhileEval.lex body | none
    let p ← WhileEval.parse ts
    guard (WhileEval.check p)
    return kind
  | ["throwValue"] => do
    guard (headerOK header)
    let .ok ts := ThrowValue.lex body | none
    let p ← ThrowValue.parse ts
    guard (ThrowValue.check p)
    return kind
  | ["tryLoop"] => do
    guard (headerOK header)
    let .ok ts := TryLoop.lex body | none
    let p ← TryLoop.parse ts
    guard (TryLoop.check p)
    return kind
  | ["tryFinally"] => do
    guard (headerOK header)
    let .ok ts := TryFinally.lex body | none
    let p ← TryFinally.parse ts
    guard (TryFinally.check p)
    return kind
  | ["dateBrand"] => do
    guard (headerOK header)
    let .ok ts := TemporalLex.lexAll body | none
    let p ← DateBrand.parse ts
    guard (DateBrand.check p)
    return kind
  | ["throwAlias"] => do
    guard (headerOK header)
    let .ok ts := ThrowAlias.lex body | none
    let p ← ThrowAlias.parse ts
    guard (ThrowAlias.check p)
    return kind
  | ["dateGetter"] => do
    guard (headerOK header)
    let .ok ts := TemporalLex.lexAll body | none
    let p ← DateGetter.parse ts
    guard (DateGetter.check p)
    return kind
  | ["throwArray"] => do
    guard (headerOK header)
    let .ok ts := ThrowArray.lex body | none
    let p ← ThrowArray.parse ts
    guard (ThrowArray.check p)
    return kind
  | ["tryForIn"] => do
    guard (headerOK header)
    let .ok ts := TryForIn.lex body | none
    let p ← TryForIn.parse ts
    guard (TryForIn.check p)
    return kind
  | ["tryFunction"] => do
    guard (headerOK header)
    let .ok ts := TryFunction.lex body | none
    let p ← TryFunction.parse ts
    guard (TryFunction.check p)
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
  | ["tryBindings"] => do
    guard (headerOK header)
    let .ok ts := TryBindings.lex body | none
    let p ← TryBindings.parse ts
    guard (TryBindings.check p)
    return kind
  | ["tryScope"] => do
    guard (headerOK header)
    let .ok ts := TryScope.lex body | none
    let p ← TryScope.parse ts
    guard (TryScope.check p)
    return kind
  | ["tryScopeEval"] => do
    guard (headerOK header)
    let .ok ts := TryScopeEval.lex body | none
    let p ← TryScopeEval.parse ts
    guard (TryScopeEval.check p)
    return kind
  | ["dateClip"] => do
    guard (headerOK header)
    let .ok ts := DateWhole.lexAll body | none
    let p ← DateClip.parse ts
    guard (DateClip.check p)
    return kind
  | ["tryCatch"] => do
    guard (headerOK header)
    let .ok ts := TryCatch.lex body | none
    let p ← TryCatch.parse ts
    guard (TryCatch.check p)
    return kind
  | ["throwCall"] => do
    guard (headerOK header)
    let .ok ts := ThrowCall.lex body | none
    let p ← ThrowCall.parse ts
    guard (ThrowCall.check p)
    return kind
  | ["dateFailure"] => do
    guard (headerOK header)
    let .ok ts := TemporalLex.lexAll body | none
    let p ← DateFailure.parse ts
    guard (DateFailure.check p)
    return kind
  | ["tryReceiver"] => do
    guard (headerOK header)
    let .ok ts := TryReceiver.lex body | none
    let p ← TryReceiver.parse ts
    guard (TryReceiver.check p)
    return kind
  | ["tryDelete"] => do
    guard (headerOK header)
    let .ok ts := TryDelete.lex body | none
    let p ← TryDelete.parse ts
    guard (TryDelete.check p)
    return kind
  | ["dateValue"] => do
    guard (headerOK header)
    let .ok ts := TemporalLex.lexAll body | none
    let p ← DateValue.parse ts
    guard (DateValue.check p)
    return kind
  | ["tryWith"] => do
    guard (headerOK header)
    let .ok ts := TryWith.lex body | none
    let p ← TryWith.parse ts
    guard (TryWith.check p)
    return kind
  | ["tryErrors"] => do
    guard (headerOK header)
    let .ok ts := TryErrors.lex body | none
    let p ← TryErrors.parse ts
    guard (TryErrors.check p)
    return kind
  | ["tryCompletion"] => do
    guard (headerOK header)
    let .ok ts := TryCompletion.lex body | none
    let p ← TryCompletion.parse ts
    guard (TryCompletion.check p)
    return kind
  | ["trySwitch"] => do
    guard (headerOK header)
    let .ok ts := TrySwitch.lex body | none
    let p ← TrySwitch.parse ts
    guard (TrySwitch.check p)
    return kind
  | ["dateOrder"] | ["dateOrderArray"] => do
    guard (headerOK header)
    let .ok ts := TemporalLex.lexAll body | none
    let p ← DateOrder.parse ts
    guard (p.goal.array == (kind == "dateOrderArray") && DateOrder.check p)
    return kind
  | ["switchMatch"] => do
    guard (headerOK header)
    let .ok ts := SwitchMatch.lex body | none
    let p ← SwitchMatch.parse ts
    guard (SwitchMatch.check p)
    return kind
  | ["tryInteger"] => do
    guard (headerOK header)
    let .ok ts := TryInteger.lex body | none
    let p ← TryInteger.parse ts
    guard (TryInteger.check p)
    return kind
  | ["staticArrow"] => do
    guard (headerOK header)
    let .ok ts := StaticArrow.lex body | none
    let p ← StaticArrow.parse ts
    guard (StaticArrow.check p)
    return kind
  | ["staticArrowUsing"] => do
    guard (headerOK header)
    let .ok ts := StaticArrowUsing.lex body | none
    let p ← StaticArrowUsing.parse ts
    guard (StaticArrowUsing.check p)
    return kind
  | ["switchScope"] => do
    guard (headerOK header)
    let .ok ts := SwitchScope.lex body | none
    let p ← SwitchScope.parse ts
    guard (SwitchScope.check p)
    return kind
  | ["switchScopeEval"] => do
    guard (headerOK header)
    let .ok ts := SwitchScopeEval.lex body | none
    let p ← SwitchScopeEval.parse ts
    guard (SwitchScopeEval.check p)
    return kind
  | ["ifChoice"] => do
    guard (headerOK header)
    let .ok ts := IfChoice.lex body | none
    let p ← IfChoice.parse ts
    guard (IfChoice.check p)
    return kind
  | ["ifChoiceEval"] => do
    guard (headerOK header)
    let .ok ts := IfChoiceEval.lex body | none
    let p ← IfChoiceEval.parse ts
    guard (IfChoiceEval.check p)
    return kind
  | ["letLine"] => do
    guard (headerOK header)
    let .ok ts := LetLine.lex body | none
    let p ← LetLine.parse ts
    guard (LetLine.check p)
    return kind
  | ["labelAwait"] => do
    guard (headerOK header)
    let .ok ts := LabelAwait.lex body | none
    let p ← LabelAwait.parse ts
    guard (LabelAwait.check p)
    return kind
  | ["labelYield"] => do
    guard (headerOK header)
    let .ok ts := LabelYield.lex body | none
    let p ← LabelYield.parse ts
    guard (LabelYield.check p)
    return kind
  | ["labelBreak"] => do
    guard (headerOK header)
    let .ok ts := LabelBreak.lex body | none
    let p ← LabelBreak.parse ts
    guard (LabelBreak.check p)
    return kind
  | ["jumpCatch"] => do
    guard (headerOK header)
    let .ok ts := JumpCatch.lex body | none
    let p ← JumpCatch.parse ts
    guard (JumpCatch.check p)
    return kind
  | ["jumpLine"] => do
    guard (headerOK header)
    let .ok ts := JumpLine.lex body | none
    let p ← JumpLine.parse ts
    guard (JumpLine.check p)
    return kind
  | ["jumpSum"] => do
    guard (headerOK header)
    let .ok ts := JumpSum.lex body | none
    let p ← JumpSum.parse ts
    guard (JumpSum.check p)
    return kind
  | ["jumpEval"] => do
    guard (headerOK header)
    let .ok ts := JumpEval.lex body | none
    let p ← JumpEval.parse ts
    guard (JumpEval.check p)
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
  | ["regExpWordIterator"] => do
    guard (headerOK header)
    let .ok ts := RegExpWordIterator.lexAll body | none
    if let some p := RegExpWordFallback.parse ts then
      if RegExpWordFallback.check p then return "regExpWordFallback"
    let program ← RegExpWordIterator.parse ts
    guard (RegExpWordIterator.check program)
    return kind
  | ["regExpWordFallback"] => do
    guard (headerOK header)
    let .ok ts := RegExpWordFallback.lexAll body | none
    let program ← RegExpWordFallback.parse ts
    guard (RegExpWordFallback.check program)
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
