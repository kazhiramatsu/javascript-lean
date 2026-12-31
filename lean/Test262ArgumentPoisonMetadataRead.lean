import Test262ArgumentPoisonMetadataCase

/-! The declaration, helper and final integrity observation share one immutable binding. Unsupported call shapes and omitted fields are rejected. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentPoisonMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionSurface (read has own call)
open ArgumentScripts (calleeKey)
open PrototypeGlobals (thrower root parent)
open BoundInvocation (Reader Input)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)
open ThrowerIntrinsic (realm Probed agrees observe)
open PrototypeGuards (Metadata Fields)

abbrev lexAll := ArgumentCallee.lexAll

def start : Input := [.word "const",.word "ThrowTypeError",.eq,.word "function",.lp,.rp,.lc,
  .str (ascii "use strict"),.semi,.word "return",.word "Object",.dot,
  .word "getOwnPropertyDescriptor",.lp,.word "arguments",.comma,.str (ascii "callee"),.rp,
  .dot,.word "get",.semi,.rc,.lp,.rp,.semi]

def capture : Reader (Metadata × Fields)
  | .word "verifyProperty"::.lp::.word "ThrowTypeError"::.comma::.str k::.comma::.lc::
      .word "value"::.colon::tail => do
    let (v,t) ← BoundInvocation.scalar tail
    let .comma::.word "writable"::.colon::.word w::.comma::.word "enumerable"::.colon::
      .word e::.comma::.word "configurable"::.colon::.word c::rest := t | none
    let rest := match rest with
      | .comma::ts => ts
      | ts => ts
    let end_ ← consume [.rc,.rp,.semi] rest
    return ((← PrototypeGuards.field k,⟨v,← PrototypeGuards.bool w,← PrototypeGuards.bool e,
      ← PrototypeGuards.bool c⟩),end_)
  | _ => none

end JsProof.Test262.ArgumentPoisonMetadata
