import Test262IntlIntrinsic

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
namespace JsProof.Test262.IntlIntrinsic.Checks
open Objects Values
open Intl.Intrinsic

def accepted (p : Bool) (s : String) :=
  match lexAll s with
  | .ok xs => (parse xs).any (verify p)
  | _ => false

def guard (arg result : String) :=
  "if(new Intl.NumberFormat('en').resolvedOptions().locale==='en'){" ++
  "Object.prototype.maximumFractionDigits=1;assert.sameValue(" ++ arg ++
  ".toLocaleString('en'),'" ++ result ++ "');}"

def poison (ctor field : String) :=
  "taintDataProperty(Intl,'" ++ ctor ++ "');" ++ field ++ ".toLocaleString();"

example : accepted true (guard "1.23" "1.23") = true := by kernel_rfl
example : accepted true (guard "1.23" "1.2") = false := by kernel_rfl
example : accepted true (guard "1 . 23" "1.23") = false := by kernel_rfl
example : accepted false (poison "NumberFormat" "0n") = true := by kernel_rfl
example : accepted true (poison "NumberFormat" "0n") = false := by kernel_rfl
example : accepted false (poison "DateTimeFormat" "0n") = false := by kernel_rfl
example : accepted false (poison "NumberFormat" "(0.0)") = true := by kernel_rfl
example : accepted false (poison "NumberFormat" "0") = false := by kernel_rfl
example : accepted false (poison "NumberFormat" "0n" ++ "void 0;") = false := by kernel_rfl

example : (frame .big false).node 3 = some (tainted .big) := (exposed .big).property
example : render .disabled large = some (Intl.Options.ascii "12345") := ungrouped
example : Number.ofNat ([[65],[],[66],[67]] : List Text).flatten.length ≠ .ofNat 2 :=
  wide _ (by decide) (by decide)
example : ¬ (3 ≤ columns [[65],[],[66]]) := by decide

end JsProof.Test262.IntlIntrinsic.Checks

#print axioms JsProof.Test262.IntlIntrinsic.passBoth
#print axioms JsProof.Test262.IntlIntrinsic.verified
#print axioms JsProof.Test262.IntlIntrinsic.requested
#print axioms JsProof.Test262.IntlIntrinsic.installed
#print axioms JsProof.Test262.IntlIntrinsic.completedCalls
#print axioms JsProof.Objects.Intl.Intrinsic.independent
#print axioms JsProof.Objects.Intl.Intrinsic.grouped
