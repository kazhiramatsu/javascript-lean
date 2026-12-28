import Test262AnnexOverwrite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AnnexOverwrite.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def rewrite (w : String) (expected : String := "v") : String :=
  "Object.defineProperty(fnGlobalObject(),'f',{value:function(){return 'v';}," ++
    "enumerable:true,writable:" ++ w ++ ",configurable:false});" ++
    "(0,eval)('{function f(){return \"v\";}}');" ++
    "assert.sameValue(typeof f,'function');assert.sameValue(f(),'" ++ expected ++ "');"

theorem equal_returns_new_identity : accepted (rewrite "true") = true := by kernel_rfl
theorem blocked_write : accepted (rewrite "false") = false := by kernel_rfl
theorem rejected_lie : accepted (rewrite "true" "other") = false := by kernel_rfl
theorem rejected_tail : accepted (rewrite "true" ++ "f();") = false := by kernel_rfl
theorem rejected_result :
    check ⟨⟨[],.direct,[],.text (GeneratorMeta.ascii "function"),.number 2⟩,.block,[]⟩ = false := by kernel_rfl

end JsProof.Test262.AnnexOverwrite.Tests

#print axioms JsProof.Test262.AnnexOverwrite.Flags
#print axioms JsProof.Test262.AnnexOverwrite.Flags.data
#print axioms JsProof.Test262.AnnexOverwrite.writable
#print axioms JsProof.Test262.AnnexOverwrite.initial
#print axioms JsProof.Test262.AnnexOverwrite.base
#print axioms JsProof.Test262.AnnexOverwrite.globalId
#print axioms JsProof.Test262.AnnexOverwrite.realm
#print axioms JsProof.Test262.AnnexOverwrite.global_ready
#print axioms JsProof.Test262.AnnexOverwrite.define
#print axioms JsProof.Test262.AnnexOverwrite.put
#print axioms JsProof.Test262.AnnexOverwrite.defined
#print axioms JsProof.Test262.AnnexOverwrite.on_fresh
#print axioms JsProof.Test262.AnnexOverwrite.own_put
#print axioms JsProof.Test262.AnnexOverwrite.anonymous
#print axioms JsProof.Test262.AnnexOverwrite.original
#print axioms JsProof.Test262.AnnexOverwrite.replacement
#print axioms JsProof.Test262.AnnexOverwrite.first
#print axioms JsProof.Test262.AnnexOverwrite.before
#print axioms JsProof.Test262.AnnexOverwrite.additional
#print axioms JsProof.Test262.AnnexOverwrite.with_existing
#print axioms JsProof.Test262.AnnexOverwrite.prepared
#print axioms JsProof.Test262.AnnexOverwrite.intact
#print axioms JsProof.Test262.AnnexOverwrite.installed
#print axioms JsProof.Test262.AnnexOverwrite.published
#print axioms JsProof.Test262.AnnexOverwrite.retained
#print axioms JsProof.Test262.AnnexOverwrite.names
#print axioms JsProof.Test262.AnnexOverwrite.run
#print axioms JsProof.Test262.AnnexOverwrite.values
#print axioms JsProof.Test262.AnnexOverwrite.globalObject
#print axioms JsProof.Test262.AnnexOverwrite.opening
#print axioms JsProof.Test262.AnnexOverwrite.attributes
#print axioms JsProof.Test262.AnnexOverwrite.prior
#print axioms JsProof.Test262.AnnexOverwrite.change
#print axioms JsProof.Test262.AnnexOverwrite.Source
#print axioms JsProof.Test262.AnnexOverwrite.source
#print axioms JsProof.Test262.AnnexOverwrite.Program
#print axioms JsProof.Test262.AnnexOverwrite.parse
#print axioms JsProof.Test262.AnnexOverwrite.Linked
#print axioms JsProof.Test262.AnnexOverwrite.linked
#print axioms JsProof.Test262.AnnexOverwrite.check
#print axioms JsProof.Test262.AnnexOverwrite.Observed
#print axioms JsProof.Test262.AnnexOverwrite.check_iff
#print axioms JsProof.Test262.AnnexOverwrite.lex
#print axioms JsProof.Test262.AnnexOverwrite.Pass
#print axioms JsProof.Test262.AnnexOverwrite.pass_sloppy
#print axioms JsProof.Test262.AnnexOverwrite.replay
#print axioms JsProof.Test262.AnnexOverwrite.no_strict
#print axioms JsProof.Test262.AnnexOverwrite.Pass.argument
#print axioms JsProof.Test262.AnnexOverwrite.Tests.equal_returns_new_identity
#print axioms JsProof.Test262.AnnexOverwrite.Tests.blocked_write
#print axioms JsProof.Test262.AnnexOverwrite.Tests.rejected_lie
#print axioms JsProof.Test262.AnnexOverwrite.Tests.rejected_tail
#print axioms JsProof.Test262.AnnexOverwrite.Tests.rejected_result
