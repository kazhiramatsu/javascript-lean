import JPreservationBridgeFile
import Test262Reflexivity

/-! Synthetic source, independent of the upstream corpus. The first
    assertion has an edition-sensitive empty slot, the second a filled
    slot and an actual catch allocation before the finalizer. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)

open JsProof.Test262.Completions (Assertion Observation World)
open JsProof.Test262.Completions.Flow (driver)

variable {cfg : Input} {strict : Bool} {prior : Constant} {p : Construct}
    {a : Assertion} {obs : Observation} {w t : World}
    {tests : List Assertion} {events : List Observation} {source : String}


def demoSource :=
  "assert.sameValue(eval('42;while(false){9;}'),undefined);" ++
  "assert.sameValue(eval('41;try{throw false;}catch(e){7;}finally{99;}'),7);"

def sample (text : String) (expected : Scalar) : Assertion :=
  ⟨(bytes text).map Char.toNat,expected,.direct,.absent⟩

def demoLeft := sample "42;while(false){9;}" .undef
def demoRight := sample "41;try{throw false;}catch(e){7;}finally{99;}" (.num 7)
def demoCases := [demoLeft,demoRight]

def directTokens (a : Assertion) (v : Lexeme) : Completions.Tokens :=
  (Completions.same ++ [.word "eval",.lp,.str a.text,.rp,.comma,v,.rp,.semi]).map
    (fun t => ⟨t,false⟩)

def demoTokens := directTokens demoLeft (.word "undefined") ++ directTokens demoRight (.number 7)

theorem demo_lex : Completions.lexAll demoSource = .ok demoTokens := by kernel_rfl
theorem demo_parse : Completions.parse demoTokens = some demoCases := by kernel_rfl
theorem demo_both : Completions.both (driver false) demoCases = true := by kernel_rfl

theorem demo_edition (mode : Bool) : agreement mode demoLeft = some false := by
  cases mode <;> kernel_rfl

theorem demo_same (mode : Bool) : agreement mode demoRight = some true := by
  cases mode <;> kernel_rfl

theorem demo_break : agreement false (sample "null;while(true){true;break;}" (.bool true)) =
    some true := by kernel_rfl

theorem demo_choice : agreement true (sample "8;if(false){4;}else{}" .undef) =
    some false := by kernel_rfl

theorem demo_skipped : agreement false
    (sample "true;try{}catch(err){6;}finally{1;}" .undef) = some false := by kernel_rfl

theorem demo_ignores_handler : agreement true
    (sample "8;try{6;}catch(e){null;}" (.num 6)) = some true := by kernel_rfl

theorem demo_wrong_binding : agreement true
    (sample "8;try{6;}catch(e2){null;}" (.num 6)) = none := by kernel_rfl

theorem demo_changed_keyword :
    agreement false (sample "8;for(;false;){}" .undef) = none := by kernel_rfl

theorem demo_restricted :
    agreement false (sample "8;try{throw\nfalse;}catch(e){}" .undef) = none := by kernel_rfl

theorem demo_unparsed_tail :
    agreement true (sample "7;while(false){}99;" .undef) = none := by kernel_rfl

theorem demo_no_directive :
    agreement false (sample "'use strict';while(false){}" .undef) = none := by kernel_rfl

theorem demo_checked (bridge : Projects (Execution.Derives cfg)) (strict : Bool) :
    ∃ events target, FileEvidence cfg strict (script strict demoSource) demoCases events target ∧
      (∃ obs prior p file o, events[0]? = some obs ∧ Pairing cfg strict demoLeft obs prior p file o ∧
        observe (o.val.atN 1) ≠ scalar demoLeft.expected) ∧
      (∃ obs prior p file o, events[1]? = some obs ∧ Pairing cfg strict demoRight obs prior p file o ∧
        observe (o.val.atN 1) = scalar demoRight.expected) := by
  obtain ⟨os,u,evidence⟩ := replay (header := "") bridge rfl rfl demo_lex demo_parse demo_both strict
  obtain ⟨a,v,p,file,o,atA,left,ne⟩ := evidence.results 0 demoLeft false rfl (demo_edition strict)
  obtain ⟨b,w,q,code,t,atB,right,eq⟩ := evidence.results 1 demoRight true rfl (demo_same strict)
  exact ⟨os,u,evidence,⟨a,v,p,file,o,atA,left,fun h => by cases ne.mp h⟩,
    ⟨b,w,q,code,t,atB,right,eq.mpr rfl⟩⟩

end JsProof.JSCert.Typed.Invariant.Script.Comparison
