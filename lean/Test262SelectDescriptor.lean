import Test262Arguments
import Test262DescriptorView
import Test262DescriptorFlow
import Test262DescriptorFactory
import Test262DescriptorMirror
import Test262DescriptorReceiver
import Test262PrototypeObservation
import Test262PrototypeChain
import Test262DescriptorSnapshot
import Test262DescriptorRecovery
import Test262DescriptorHidden
import Test262DescriptorCallbacks
import Test262DescriptorLine
import Test262ArrayShadow
import Test262LengthOperand
import Test262DescriptorBag
import Test262Source

/-! Fast descriptor discovery shares the general driver's parser order.
Reuse search tokens across compatible grammars. Dynamic keys and length
expressions need their own lexers, even when the search lexer fails. -/
set_option backward.match.sparseCases false
namespace JsProof.Discovery
open JsProof.Test262 JsProof.Values

private def descriptorBag (body : String) : Option String := do
  let .ok ts := DescriptorBag.lexAll body | none
  let p ← DescriptorBag.parse ts
  guard (DescriptorBag.check p)
  return "descriptorBag"

def mappedArgumentTokens (wanted : Destructuring.Write.Modes) (helpers : Bool)
    (ts : Lex.Tokens) : Option String := do
  let p ← ArgumentScripts.parseProgram ts
  guard (ArgumentScripts.check wanted helpers p)
  return if helpers then "argumentMapProperties" else "argumentMap"

def descriptorTokens (wanted : Destructuring.Write.Modes) (helpers : Bool)
    (body : String) (ts : Lex.Tokens) : Option String := do
  if let some p := DescriptorScripts.parse ts then
    if DescriptorScripts.check wanted helpers p then
      return if helpers then "descriptorProperties" else "descriptor"
  let .both := wanted | none
  if let some p := DescriptorView.parse ts then
    if DescriptorView.check .both helpers p then
      return if helpers then "descriptorViewHelper" else "descriptorView"
  if let some p := DescriptorFlow.parse ts then
    if DescriptorFlow.check .both helpers p then
      return if helpers then "descriptorFlowHelper" else "descriptorFlow"
  if let some p := DescriptorFactory.parse ts then
    if DescriptorFactory.check .both helpers p then
      return if helpers then "descriptorFactoryHelper" else "descriptorFactory"
  if let some p := DescriptorReceiver.parse ts then
    if DescriptorReceiver.check .both helpers p then
      if helpers then return "descriptorReceiverHelper"
      -- Overlap with an existing bag proof keeps the earlier grammar.
      return (descriptorBag body).getD "descriptorReceiver"
  if let some p := PrototypeObservation.parse ts then
    if PrototypeObservation.check .both helpers p then
      return if helpers then "prototypeObservationHelper" else "prototypeObservation"
  if helpers then
    if let some p := DescriptorSnapshot.parse ts then
      if DescriptorSnapshot.check .both true p then return "descriptorSnapshotHelper"
    if let some p := DescriptorRecovery.parse ts then
      if DescriptorRecovery.check .both true p then return "descriptorRecoveryHelper"
  if let some p := PrototypeChain.parse ts then
    if PrototypeChain.check .both helpers p then
      return if helpers then "prototypeChainHelper" else "prototypeChain"
  guard (!helpers)
  if let some p := DescriptorMirror.parse ts then
    if DescriptorMirror.check .both false p then return "descriptorMirror"
  if let some p := DescriptorHidden.parse ts then
    if DescriptorHidden.check .both false p then return "descriptorHidden"
  if let some p := DescriptorCallbacks.parse ts then
    if DescriptorCallbacks.check .both false p then return "descriptorCallbacks"
  let p ← DescriptorLine.parse ts
  guard (DescriptorLine.check .both false p)
  return "descriptorLine"

def descriptorExtras (helpers : Bool) (body : String) : Option String := do
  guard (!helpers)
  if let .ok ts := ArrayShadow.lexAll body then
    if let some p := ArrayShadow.parse ts then
      if ArrayShadow.check p then return "arrayShadow"
  if let .ok ts := LengthOperand.lexAll body then
    if let some p := LengthOperand.parse ts then
      if LengthOperand.check p then return "lengthOperand"
  descriptorBag body

private def descriptorMode (kind : String) : Option (Bool × Destructuring.Write.Modes) := do
  match kind.splitOn "/descriptor/" with
  | [before,after] =>
    let some base := (before.splitOn "/").getLast? | none
    guard (["positive","properties","arrayScript","classComputed","spread"].contains base)
    let some mode := (after.splitOn "/").head? | none
    let wanted : Destructuring.Write.Modes ← match mode with
      | "both" => some .both
      | "strict" => some .strict
      | "sloppy" => some .sloppy
      | _ => none
    return (base == "properties",wanted)
  | [other] =>
    guard (["intrinsicOwn","intrinsicIntegrity","ownCheck","objectLineage",
      "intrinsicType/intrinsicOwn","intrinsicType/objectLineage","keyOperand","freshSeal"].contains other)
    return (false,.both)
  | _ => none

def descriptors (kind header body : String) : Option String := do
  guard (headerOK header)
  let (helpers,wanted) ← descriptorMode kind
  if let .ok ts := SearchScripts.lexAll body then
    if let some profile := descriptorTokens wanted helpers body ts then return profile
    -- Only composite descriptor queries run the mapped-argument grammar.
    -- Other tags need their own fallback even with an identical body.
    if kind.contains "/descriptor/" then
      if let some profile := mappedArgumentTokens wanted helpers ts then return profile
  let .both := wanted | none
  descriptorExtras helpers body

end JsProof.Discovery
