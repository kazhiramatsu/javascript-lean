import Test262AccessorSurface
import Test262ProtocolProperty
import Test262Properties
import Test262ClassProperties
import Test262Constants
import Test262Field
import Test262StringAnnexProperties
import Test262SpeciesProperty
import Test262SpeciesEditProperty
import Test262FunctionMetadata
import Test262ClassGrammar
import Test262PrivateGenerator
import Test262IntrinsicVerify
import Test262PrimitiveDescriptor
import Test262SymbolDescriptor

/-!
The general selector and the short driver share the property-helper
grammars. A more specific outer tag is a fallback only after all
primary checks fail. Candidate discovery never grants a proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Discovery
open JsProof.Test262 JsProof.Values

private def stringAnnexProperties (body : String) : Bool := Id.run do
  let .ok ts := StringAnnexProperties.lexAll body | return false
  let some p := StringAnnexProperties.parse ts | return false
  return !p.isEmpty && StringAnnexProperties.check p

private def properties (body : String) : Bool := Id.run do
  let .ok ts := Source.lexAll body | return false
  let some ss := Properties.parse ts | return false
  return !ss.isEmpty && Properties.check (Properties.familyWithGlobals ss) ss

private def constants (body : String) : Bool := Id.run do
  let .ok ts := Source.lexAll body | return false
  let some ss := Constants.parse ts | return false
  return !ss.isEmpty && Constants.check ss

private def arraySpeciesProperty (body : String) : Bool := Id.run do
  let .ok ts := SpeciesProperties.lexAll body | return false
  let some p := SpeciesProperties.parse ts | return false
  return SpeciesProperties.check p

private def arraySpeciesEditProperty (body : String) : Bool := Id.run do
  let .ok ts := SpeciesEditProperties.lexAll body | return false
  let some p := SpeciesEditProperties.parse ts | return false
  return SpeciesEditProperties.check p

private def classProperties (body : String) : Bool := Id.run do
  let .ok ts := Classes.lexAll body | return false
  let some p := Classes.WithProperties.parse ts | return false
  return !p.statements.isEmpty && p.check

private def fieldPropertiesCandidate (body : String) : Bool :=
  match Classes.Fields.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.Fields.parse ts with
    | some p => p.check
    | none => false

def classGrammarCandidate (propertyHelper : Bool) (body : String) : Bool :=
  match Classes.Grammar.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.Grammar.parse ts with
    | some p => p.check propertyHelper
    | none => false

private def functionMetadataCandidate (body : String) : Bool :=
  match FunctionMetadata.lexAll body with
  | .error _ => false
  | .ok ts =>
    match FunctionMetadata.parse ts with
    | some p => p.check
    | none => false

def privateGeneratorCandidate (helpers : Bool) (body : String) : Bool :=
  match Classes.PrivateGenerator.lexAll body with
  | .error _ => false
  | .ok ts =>
    match Classes.PrivateGenerator.parse ts with
    | some p => p.check helpers
    | none => false

def intrinsicVerifyCandidate (body : String) : Bool :=
  match IntrinsicVerify.lexAll body with
  | .error _ => false
  | .ok ts =>
    match IntrinsicVerify.parse ts with
    | some p => p.check
    | none => false

def primaryProperties (header body : String) : Option String :=
  if !headerOK header then none
  else if properties body then some "properties"
  else if stringAnnexProperties body then some "stringAnnexProperties"
  else if arraySpeciesProperty body then some "arraySpeciesProperty"
  else if arraySpeciesEditProperty body then some "arraySpeciesEditProperty"
  else if constants body then some "constants"
  else if classProperties body then some "classProperties"
  else if fieldPropertiesCandidate body then some "fieldProperties"
  else if classGrammarCandidate true body then some "classGrammarProperties"
  else if functionMetadataCandidate body then some "functionMetadata"
  else if privateGeneratorCandidate true body then some "privateGeneratorProperties"
  else none

def primitiveDescriptorProperty (body : String) : Bool := Id.run do
  let .ok ts := PrimitiveDescriptor.lexAll body | return false
  let some p := PrimitiveDescriptor.parse ts | return false
  return PrimitiveDescriptor.check p

def symbolDescriptorProperty (body : String) : Bool := Id.run do
  let .ok ts := SymbolDescriptor.lexAll body | return false
  let some p := SymbolDescriptor.parse ts | return false
  return SymbolDescriptor.check p

private def specialProperty (kind body : String) : Bool := Id.run do
  if kind == "accessorSurface" then
    let .ok ts := AccessorSurface.lexAll body | return false
    let some p := AccessorSurface.parse ts | return false
    return AccessorSurface.check p
  let .ok ts := ProtocolProperty.lexAll body | return false
  let some p := ProtocolProperty.parse ts | return false
  return ProtocolProperty.check p

/-- Match complete tags only. Partial matches must go through the
    general selector, which implements the other grammar combinations. -/
def propertyChain (kind header body : String) : Option String := do
  guard (headerOK header)
  if kind == "accessorSurface" || kind == "protocolProperty" then
    if specialProperty kind body then return kind
    guard (intrinsicVerifyCandidate body)
    return "intrinsicVerify"
  let (verify,primitive,symbol) ← match kind with
    | "properties" => some (false,false,false)
    | "intrinsicVerify/properties" => some (true,false,false)
    | "primitiveDescriptor/intrinsicVerify/properties" => some (true,true,false)
    | "symbolDescriptor/intrinsicVerify/properties" => some (true,false,true)
    | "symbolDescriptor/primitiveDescriptor/intrinsicVerify/properties" => some (true,true,true)
    | _ => none
  if let some primary := primaryProperties header body then return primary
  if verify && intrinsicVerifyCandidate body then return "intrinsicVerify"
  if primitive && primitiveDescriptorProperty body then return "primitiveDescriptor"
  if symbol && symbolDescriptorProperty body then return "symbolDescriptor"
  none

end JsProof.Discovery
