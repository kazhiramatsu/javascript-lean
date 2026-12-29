import Test262Async
import Test262AsyncGen
import Test262AsyncYieldMethod
import Test262AsyncYieldTicks
import Test262AsyncYieldIdentifier
import Test262AsyncYieldFlow
import Test262AsyncConstruct
import Test262AsyncReentry
import Test262AsyncFromHelpers
import Test262AsyncFromSync
import Test262AsyncForbidden
import Test262AsyncGeneratorBrand
import Test262AsyncGeneratorGetter
import Test262AsyncGeneratorRequests
import Test262AsyncGeneratorQueue
import Test262AsyncReturned
import Test262AsyncYieldStar
import Test262AsyncSpread
import Test262AsyncPromiseTry
import Test262AsyncPromiseMixed
import Test262AsyncPromiseCapability
import Test262AsyncPromiseFinally
import Test262AsyncPromisePrototype
import Test262AsyncPromiseInputs
import Test262AsyncPromiseReaction
import Test262AsyncPromiseResolve
import Test262AsyncPromiseOrder
import Test262AsyncThenable
import Test262AsyncPromiseDispatch
import Test262AsyncPromiseInvoke
import Test262AsyncPromiseIter
import Test262AsyncClassBare
import Test262AsyncClassAll
import Test262ArgumentCalls
import Test262AsyncElements
import Test262AsyncParams
import Test262AsyncReject
import Test262AsyncDelegate
import Test262AsyncHead
import Test262AsyncNull
import Test262AsyncTicks
import Test262AsyncForYield
import Test262AsyncForWritePromise
import Test262PromiseMethod
import Test262AsyncForBinding
import Test262AsyncBinding
import Test262AsyncClose
import Test262AsyncRelationBrand
import Test262AsyncAtomicImmediate
import Test262AsyncAtomicDeadline
import Test262AsyncAtomicNotify
import Test262AsyncLiteralSuper
import Test262AsyncPrivateCall
import Lean.Data.Json

/- Fast candidate discovery only. The proof run separately rechecks every
source, intermediate result and proposition in the kernel. -/
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
open JsProof.Test262 JsProof.Values

private def asyncFromHelpersCandidate (body : String) : Bool :=
  match AsyncFromHelpers.lexAll body with
  | .error _ => false
  | .ok ts =>
    match AsyncFromHelpers.parse ts with
    | some p => p.check
    | none => false

private def asyncReentryCandidate (body : String) : Bool :=
  match AsyncReentry.lexAll body with
  | .error _ => false
  | .ok ts =>
    match AsyncReentry.parse ts with
    | some p => AsyncReentry.checkFor true p
    | none => false

private def asyncConstructCandidate (body : String) : Bool :=
  match AsyncConstruct.lexAll body with
  | .error _ => false
  | .ok ts =>
    match AsyncConstruct.parse ts with
    | some p => AsyncConstruct.checked p
    | none => false

private def asyncYieldFlowCandidate (policy : Bool) (body : String) : Bool :=
  match AsyncYieldFlow.lexAll body with
  | .error _ => false
  | .ok ts =>
    match AsyncYieldFlow.parse ts with
    | some p => AsyncYieldFlow.check policy p
    | none => false

private def asyncYieldIdentifierCandidate (asyn : Bool) (body : String) : Bool :=
  match AsyncYieldIdentifier.lexAll body with
  | .error _ => false
  | .ok ts =>
    match AsyncYieldIdentifier.parse ts with
    | some p => AsyncYieldIdentifier.check asyn p
    | none => false

private def asyncYieldTicksCandidate (body : String) : Bool :=
  match AsyncYieldTicks.lexAll body with
  | .error _ => false
  | .ok ts =>
    match AsyncYieldTicks.parse ts with
    | some p => AsyncYieldTicks.check p
    | none => false

private def asyncYieldMethodCandidate (body : String) : Bool :=
  match AsyncYieldMethod.lexAll body with
  | .error _ => false
  | .ok ts =>
    match AsyncYieldMethod.parse ts with
    | some p => AsyncYieldMethod.check p
    | none => false

private def asyncFromSyncCandidate (body : String) : Bool :=
  match AsyncFromSync.lexAll body with
  | .error _ => false
  | .ok ts =>
    match AsyncFromSync.parse ts with
    | some p => AsyncFromSync.checkFor true p
    | none => false

private def asyncForbiddenCandidate (body : String) : Bool :=
  match AsyncForbidden.lexAll body with
  | .error _ => false
  | .ok ts =>
    match AsyncForbidden.parse ts with
    | some p => p.check
    | none => false

private def asyncGen (body : String) : Bool := Id.run do
  let .ok ts := AsyncGen.lexAll body | return false
  let some p := AsyncGen.parse ts | return false
  return p.check

private def asyncParams (body : String) : Bool := Id.run do
  let .ok ts := AsyncParams.lexAll body | return false
  let some p := AsyncParams.parse ts | return false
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

private def asynchronous (body : String) : Bool := Id.run do
  let .ok ts := Async.lexAll body | return false
  let some p := Async.parse ts | return false
  return p.check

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

private def asyncForYieldCandidate (body : String) : Bool := Id.run do
  let .ok ts := AsyncForYield.lexAll body | return false
  let some p := AsyncForYield.parse ts | return false
  return p.all

private def asyncTicksCandidate (body : String) : Bool := Id.run do
  let .ok ts := AsyncTicks.lexAll body | return false
  let some p := AsyncTicks.parse ts | return false
  return p.check

private def admitsAsyncHead (body : String) : Bool := Id.run do
  let .ok ts := AsyncHead.lexAll body | return false
  let some p := AsyncHead.parse ts | return false
  return p.check

private def admitsAsyncNull (body : String) : Bool := Id.run do
  let .ok ts := AsyncNull.lexAll body | return false
  let some p := AsyncNull.parse ts | return false
  return p.check

private def argumentCalls (body : String) : Bool := Id.run do
  let .ok ts := ArgumentCalls.lexAll body | return false
  let some p := ArgumentCalls.parse ts | return false
  return p.check true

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

private def asyncGeneratorGetter (body : String) : Bool := Id.run do
  let .ok ts := AsyncGeneratorGetter.lexAll body | return false
  let some p := AsyncGeneratorGetter.parse ts | return false
  return p.check

private def asyncGeneratorBrand (body : String) : Bool := Id.run do
  let .ok ts := AsyncGeneratorBrand.lexAll body | return false
  let some p := AsyncGeneratorBrand.parse ts | return false
  return p.check

private def asyncGeneratorRequests (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := AsyncGeneratorRequests.lexAll body | return false
  let some p := AsyncGeneratorRequests.parse helper ts | return false
  return p.check

private def asyncGeneratorQueue (body : String) : Bool := Id.run do
  let .ok ts := AsyncGeneratorQueue.lexAll body | return false
  let some p := AsyncGeneratorQueue.parse ts | return false
  return p.check

private def asyncReturned (body : String) : Bool := Id.run do
  let .ok ts := AsyncReturned.lexAll body | return false
  let some p := AsyncReturned.parse ts | return false
  return p.check

private def asyncYieldStar (body : String) : Bool := Id.run do
  let .ok ts := AsyncYieldStar.lexAll body | return false
  let some p := AsyncYieldStar.parse ts | return false
  return p.check

private def asyncSpread (helper : Bool) (body : String) : Bool := Id.run do
  let .ok ts := AsyncSpread.lexAll body | return false
  let some p := AsyncSpread.parse ts | return false
  return p.check helper

private def asyncPrivateCallCandidate (body : String) : Bool :=
  match AsyncPrivateCall.lex body with
  | .error _ => false
  | .ok ts =>
    match AsyncPrivateCall.parse ts with
    | some p => AsyncPrivateCall.check p
    | none => false

private def asyncRelationBrandCandidate (body : String) : Bool :=
  match AsyncRelationBrand.lex body with
  | .error _ => false
  | .ok ts =>
    match AsyncRelationBrand.parse ts with
    | some p => AsyncRelationBrand.check p
    | none => false

private def asyncAtomicNotifyCandidate (body : String) : Bool :=
  match AsyncAtomicNotify.lex body with
  | .error _ => false
  | .ok ts =>
    match AsyncAtomicNotify.parse ts with
    | some p => AsyncAtomicNotify.check p
    | none => false

private def asyncAtomicDeadlineCandidate (body : String) : Bool :=
  match AsyncAtomicDeadline.lex body with
  | .error _ => false
  | .ok ts =>
    match AsyncAtomicDeadline.parse ts with
    | some p => AsyncAtomicDeadline.check p
    | none => false

private def asyncAtomicImmediateCandidate (body : String) : Bool :=
  match AsyncAtomicImmediate.lex body with
  | .error _ => false
  | .ok ts =>
    match AsyncAtomicImmediate.parse ts with
    | some p => AsyncAtomicImmediate.check p
    | none => false

private def asyncLiteralSuperCandidate (body : String) : Bool :=
  match AsyncLiteralSuper.lex body with
  | .error _ => false
  | .ok ts =>
    match AsyncLiteralSuper.parse ts with
    | some p => AsyncLiteralSuper.check p
    | none => false

private def chooseAsync (kind mode header body : String) : Option String := do
  guard (headerOK header)
  let helper := kind == "asyncBindingProperties"
  if !helper then
    if mode == "both" && asyncConstructCandidate body then return "asyncGeneratorConstruct"
    if mode == "both" && asyncReentryCandidate body then return "asyncGeneratorReentry"
    if mode == "both" && asyncFromSyncCandidate body then return "asyncFromSync"
    if mode == "sloppy" && asyncForbiddenCandidate body then return "asyncForbidden"
    if asynchronous body then return "async"
    if asyncGen body then return "asyncGen"
    if mode == "both" && asyncSpread false body then return "asyncSpread"
    if mode == "both" && asyncYieldStar body then return "asyncYieldStar"
    if mode == "both" && asyncGeneratorGetter body then return "asyncGeneratorGetter"
    if mode == "both" && asyncGeneratorBrand body then return "asyncGeneratorBrand"
    if mode == "both" && asyncGeneratorRequests false body then return "asyncGeneratorRequests"
    if mode == "both" && asyncGeneratorQueue body then return "asyncGeneratorQueue"
    if mode == "both" && asyncReturned body then return "asyncReturned"
    if mode == "both" && asyncParams body then return "asyncParams"
    if mode == "both" && asyncRelationBrandCandidate body then return "asyncRelationBrand"
    if mode == "both" && asyncAtomicNotifyCandidate body then return "asyncAtomicNotify"
    if mode == "both" && asyncAtomicDeadlineCandidate body then return "asyncAtomicDeadline"
    if mode == "both" && asyncAtomicImmediateCandidate body then return "asyncAtomicImmediate"
    if mode == "both" && asyncLiteralSuperCandidate body then return "asyncLiteralSuper"
    if mode == "both" && asyncPrivateCallCandidate body then return "asyncPrivateCall"
    if mode == "both" && asyncClassBare body then return "asyncClassBare"
    if mode == "both" && argumentCalls body then return "asyncArgumentCalls"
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

private def asyncPromiseOrder (compare : Bool) (body : String) : Bool := Id.run do
  let .ok ts := AsyncPromiseOrder.lexAll body | return false
  let some p := AsyncPromiseOrder.parse compare ts | return false
  return p.check

private def choose (kind header body : String) : Option String :=
  match kind.splitOn "/" with
  | ["asyncPromiseFinallyConstructor"] =>
    if headerOK header && promiseFinally true body then some kind else none
  | ["asyncYieldMethod"] => do
    guard (headerOK header)
    guard (asyncYieldMethodCandidate body)
    return kind
  | ["asyncYieldTicks"] => do
    guard (headerOK header)
    guard (asyncYieldTicksCandidate body)
    return kind
  | ["yieldIdentifierSloppy"] | ["asyncYieldIdentifierSloppy"] => do
    guard (headerOK header)
    guard (asyncYieldIdentifierCandidate (kind == "asyncYieldIdentifierSloppy") body)
    return kind
  | ["asyncYieldFlow"] | ["asyncYieldFlowConstructor"] => do
    guard (headerOK header)
    guard (asyncYieldFlowCandidate (kind == "asyncYieldFlowConstructor") body)
    return kind
  | ["asyncPromiseTryArgs"] =>
    if headerOK header && promiseTry true body then some kind else none
  | ["asyncNull"] =>
    if !headerOK header then none
    else if asyncFromHelpersCandidate body then some "asyncFromHelpers"
    else if admitsAsyncNull body then some kind
    else if asyncGeneratorRequests true body then some "asyncGeneratorAwaitRequests"
    else if promiseTry false body then some "asyncPromiseTry"
    else if asyncPromiseResolve true body then some "asyncPromiseResolveHelper"
    else none
  | ["asyncPromiseOrderCompare"] =>
    if headerOK header && asyncPromiseOrder true body then some kind else none
  | ["asyncPromiseSequence"] =>
    if !headerOK header then none
    else if promiseMethod true body then some kind
    else if asyncThenable true body then some "asyncThenableHelper"
    else if asyncPromiseOrder false body then some "asyncPromiseOrder"
    else if promiseReaction true .both body then some "asyncPromiseReactionHelper"
    else if promiseMixed true body then some "asyncPromiseMixedHelper"
    else if promiseInputs true body then some "asyncPromiseInputsHelper"
    else none
  | ["asyncBindingCompare"] =>
    if !headerOK header then none
    else if asyncBinding false body then some kind
    else if asyncTicksCandidate body then some "asyncTicks"
    else if asyncSpread true body then some "asyncSpreadCompare"
    else none
  | [k,mode] => do
    guard (k == "async" || k == "asyncBindingProperties")
    guard (["both","strict","sloppy"].contains mode)
    chooseAsync k mode header body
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
