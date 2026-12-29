import Test262AnnexLocalContrast
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AnnexLocal.Contrast.Tests


def check (which : Program → Bool) (body : String) : Bool :=
  match lex body with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => which p

def outerCall := "function g(){{function f(){return 8;}{function f(){return 3;}}}assert.sameValue(f(),"
def both := "{function a(){/*first*/}function a(){}}"
def neither := "let x\nswitch(x){case 1:function a(){}case 2:function a(){/*second*/}}"

example : check divergence (outerCall ++ "8);}g();") = true := by kernel_rfl
example : check divergence (outerCall ++ "3);}g();") = false := by kernel_rfl
example : check ordinary (outerCall ++ "8);}g();") = false := by kernel_rfl
example : check diagnostic (outerCall ++ "8);}g();") = false := by kernel_rfl
example : check divergence "function g(){{function f(){return 5;}{function f(){return 5;}}}assert.sameValue(f(),5);}g();" = false := by kernel_rfl
example : check diagnostic both = true := by kernel_rfl
example : check diagnostic neither = true := by kernel_rfl
example : check ordinary both = false := by kernel_rfl
example : check ordinary neither = false := by kernel_rfl
example : check divergence both = false := by kernel_rfl
example : check diagnostic (both ++ "a();") = false := by kernel_rfl
example : check diagnostic "{function a(){} var a;}" = false := by kernel_rfl


end JsProof.Test262.AnnexLocal.Contrast.Tests

#print axioms JsProof.Test262.AnnexLocal.Contrast.overwritten
#print axioms JsProof.Test262.AnnexLocal.Contrast.writes_twice
#print axioms JsProof.Test262.AnnexLocal.Contrast.differs
#print axioms JsProof.Test262.AnnexLocal.Contrast.detected
#print axioms JsProof.Test262.AnnexLocal.Contrast.Observation
#print axioms JsProof.Test262.AnnexLocal.Contrast.standard
#print axioms JsProof.Test262.AnnexLocal.Contrast.atEntry
#print axioms JsProof.Test262.AnnexLocal.Contrast.prior
#print axioms JsProof.Test262.AnnexLocal.Contrast.later
#print axioms JsProof.Test262.AnnexLocal.Contrast.published
#print axioms JsProof.Test262.AnnexLocal.Contrast.extra
#print axioms JsProof.Test262.AnnexLocal.Contrast.expected
#print axioms JsProof.Test262.AnnexLocal.Contrast.distinct
#print axioms JsProof.Test262.AnnexLocal.Contrast.callable_last
#print axioms JsProof.Test262.AnnexLocal.Contrast.ordinary
#print axioms JsProof.Test262.AnnexLocal.Contrast.divergence
#print axioms JsProof.Test262.AnnexLocal.Contrast.diagnostic
#print axioms JsProof.Test262.AnnexLocal.Contrast.Diverges
#print axioms JsProof.Test262.AnnexLocal.Contrast.Diagnosed
#print axioms JsProof.Test262.AnnexLocal.Contrast.ordinary_sloppy
#print axioms JsProof.Test262.AnnexLocal.Contrast.divergent
#print axioms JsProof.Test262.AnnexLocal.Contrast.diagnosed
