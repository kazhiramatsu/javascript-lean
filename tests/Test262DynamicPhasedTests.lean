import Test262DynamicPhased
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DynamicPhased.Control

open DynamicDormant

theorem sourceClosure : ∀ strict, Phased.Observes .source strict
    "(async () => await import.source('unused.mod'));" true :=
  Phased.measured (by kernel_rfl)

theorem sourceDecl : ∀ strict, Phased.Observes .source strict
    "function fn(){ return import.source('read-only.wasm'); }" false :=
  Phased.measured (by kernel_rfl)

theorem capturedSource : (Phased.decode .source true
    "let f = () => import.source('ab');").map (fun p => (p.closure true).code) =
    some (some (.arrowExpr,.source [97,98])) := by kernel_rfl

theorem deferredDecl : ∀ strict, Phased.Observes .deferred strict
    "async function *f(){ await import.defer('some.js') }" false :=
  Phased.measured (by kernel_rfl)

theorem duplicate : ∀ strict, Phased.Observes .source strict
    "var smoosh; function smoosh(){} async function f() { import.source('unused'); }" false :=
  Phased.measured (by kernel_rfl)

theorem phaseMismatch :
    Phased.predicts .source "function fn(){ import.defer('unused') }" false = false :=
  by kernel_rfl

theorem ordinary :
    Phased.predicts .source "function fn(){ import('unused') }" false = false :=
  by kernel_rfl

theorem notDeclaration :
    Phased.predicts .source "(async () => await import.source('a'));" false = false :=
  by kernel_rfl

theorem invocation :
    Phased.predicts .source "let f = () => import.source('a'); f();" false = false :=
  by kernel_rfl

theorem lineBreak :
    Phased.predicts .source "function fn(){return\n import.source('a')}" false = false :=
  by kernel_rfl

theorem spread :
    Phased.predicts .source "function fn(){ import.source(...xs) }" false = false :=
  by kernel_rfl

theorem empty :
    Phased.predicts .source "function fn(){ import.source() }" false = false :=
  by kernel_rfl

theorem confusing :
    Phased.predicts .source "function fn(){ import.source.source('a') }" false = false :=
  by kernel_rfl

end JsProof.Test262.DynamicPhased.Control

#print axioms JsProof.Test262.DynamicDormant.Request.Grammar
#print axioms JsProof.Test262.DynamicDormant.Request.permitted
#print axioms JsProof.Test262.DynamicDormant.request
#print axioms JsProof.Test262.DynamicDormant.parseWith
#print axioms JsProof.Test262.DynamicDormant.exact_phase
#print axioms JsProof.Test262.DynamicDormant.Phased.measured
#print axioms JsProof.Test262.DynamicDormant.Phased.untouched
#print axioms JsProof.Test262.DynamicDormant.Phased.exclusive
#print axioms JsProof.Test262.DynamicPhased.Control.sourceClosure
#print axioms JsProof.Test262.DynamicPhased.Control.sourceDecl
#print axioms JsProof.Test262.DynamicPhased.Control.capturedSource
#print axioms JsProof.Test262.DynamicPhased.Control.deferredDecl
#print axioms JsProof.Test262.DynamicPhased.Control.duplicate
#print axioms JsProof.Test262.DynamicPhased.Control.phaseMismatch
#print axioms JsProof.Test262.DynamicPhased.Control.ordinary
#print axioms JsProof.Test262.DynamicPhased.Control.notDeclaration
#print axioms JsProof.Test262.DynamicPhased.Control.invocation
#print axioms JsProof.Test262.DynamicPhased.Control.lineBreak
#print axioms JsProof.Test262.DynamicPhased.Control.spread
#print axioms JsProof.Test262.DynamicPhased.Control.empty
#print axioms JsProof.Test262.DynamicPhased.Control.confusing
