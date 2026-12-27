import Test262DeleteFinal
import Test262Reflexivity

/-!
Synthetic controls for strict failure, parsing and arbitrary snapshots.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteFinal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global scope Target)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Deletion.StrictLoop

set_option Elab.async false
set_option maxHeartbeats 2300000
#print axioms JsProof.Objects.Deletion.StrictLoop.never_false
#print axioms JsProof.Objects.Deletion.StrictLoop.direct
#print axioms JsProof.Objects.Deletion.StrictLoop.Visit.runs
#print axioms JsProof.Objects.Deletion.StrictLoop.total
#print axioms JsProof.Objects.Deletion.StrictLoop.Visit.next
#print axioms JsProof.Objects.Deletion.StrictLoop.Visit.frame
#print axioms JsProof.Objects.Deletion.StrictLoop.Walk.runs
#print axioms JsProof.Objects.Deletion.StrictLoop.Walk.length
#print axioms JsProof.Objects.Deletion.StrictLoop.Walk.frame
#print axioms JsProof.Objects.Deletion.StrictLoop.Walk.preserved
#print axioms JsProof.Objects.Deletion.StrictLoop.any_keys
#print axioms JsProof.Objects.Deletion.StrictLoop.checked
#print axioms JsProof.Objects.Deletion.StrictLoop.Checked.complete
#print axioms JsProof.Objects.Deletion.StrictLoop.Checked.unique
#print axioms JsProof.Objects.Deletion.StrictLoop.Walk.at_index
#print axioms JsProof.Objects.Deletion.StrictLoop.Checked.index
#print axioms JsProof.Test262.DeleteFinal.parse
#print axioms JsProof.Test262.DeleteFinal.Program.both
#print axioms JsProof.Test262.DeleteFinal.Program.strictOnly
#print axioms JsProof.Test262.DeleteFinal.Length.verified
#print axioms JsProof.Test262.DeleteFinal.Length.checked
#print axioms JsProof.Test262.DeleteFinal.walked_iff
#print axioms JsProof.Test262.DeleteFinal.Prevent.verified
#print axioms JsProof.Test262.DeleteFinal.Prevent.sloppy
#print axioms JsProof.Test262.DeleteFinal.Prevent.checked
#print axioms JsProof.Test262.DeleteFinal.check_iff
#print axioms JsProof.Test262.DeleteFinal.pass
#print axioms JsProof.Test262.DeleteFinal.passBoth
#print axioms JsProof.Test262.DeleteFinal.passSloppy
#print axioms JsProof.Test262.DeleteFinal.passStrict

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

def fresh : Object := {properties := [
  (key "fixed",.data (num 4) false false false),
  (key "nullable",.accessor none none false true),
  (key "other",.fresh (num 5))]}
def realm : World := ⟨[fresh],{}⟩

theorem observations : (run CompoundAccess.plain 0 (GeneratorMeta.ascii "other") realm
    [str "fixed",str "nullable",str "nullable",str "other"]).map Prod.fst =
    some [.caught,.assigned,.assigned,.skip] := by kernel_rfl

def sealedCode (error : String) :=
  "var a={x:5,get y(){return 6;},};delete a.x;Object.preventExtensions(a);assert.throws(" ++
    error ++ ",function(){a.x=7;});"

def loopCode (step final : String) :=
  "var reNames=Object.getOwnPropertyNames(RegExp);for(var i=0,len=reNames.length;i<len;i" ++
    step ++ "){var reName=reNames[i];if(reName!=='example'){var deleted='pending';" ++
    "try{deleted=delete RegExp[reName];}catch(err){if(!(err instanceof TypeError)){" ++
    "throw new Test262Error('bad'+err);}}if(deleted===" ++ final ++
    "){throw new Test262Error('failed');}}}"

theorem prevented : accepted (sealedCode "TypeError") Program.strictOnly = true := by kernel_rfl
theorem error_class : accepted (sealedCode "RangeError") Program.strictOnly = false := by kernel_rfl
theorem guard_checked : accepted (loopCode "++" "false") Program.strictOnly = true := by kernel_rfl
theorem wrong_guard : accepted (loopCode "++" "true") Program.strictOnly = false := by kernel_rfl
theorem bad_increment : accepted (loopCode "/*\n*/++" "false") Program.strictOnly =
    false := by kernel_rfl
theorem changed_descriptor :
    accepted "var a=new RegExp();var b=delete RegExp.prototype;" Program.both =
      false := by kernel_rfl
theorem initialized_then_deleted : Program.both .constructorLength = true := by kernel_rfl
end JsProof.Test262.DeleteFinal
