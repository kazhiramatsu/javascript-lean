import FlowDescriptorsControl
import FlowDescriptorsVerify
import FlowDescriptorsState

/-!
Compile each statement to its operands, effect and observations. Both
property-helper forms require the pinned helper to be present. Always
check the callback validity bit before resuming another statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 5000
namespace JsProof.Test262.Descriptors
open Values Objects DescriptorScripts
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next lift normal require inspect prepare)

variable {sys : Runtime} {h t u : Store} {strict helper : Bool}
  {x : V} {result : Objects.Completion V} {e : DescriptorScripts.Expr} {a : DescriptorScripts.Action}
variable {target key expected : DescriptorScripts.Expr} {undo : Bool} {s : Statement}

def verifyArgs (target key expected : DescriptorScripts.Expr) (undo : Bool) : Code Unit :=
  guarded (expectation expected) <|
  normal (expr target) fun obj => normal (expr key) fun name => normal (expr expected) fun desc =>
    verification obj name desc undo

theorem verifyArgs_iff : Runs sys (verifyArgs target key expected undo) h () t ↔
    Verified h target key expected undo t := by
  rw [verifyArgs,guarded_iff,Verified]
  apply and_congr_right
  intro _
  rw [Flow.ObjectEffect.normal_iff]
  constructor
  · rintro ⟨obj,a,base,rest⟩
    obtain ⟨name,b,index,more⟩ := Flow.ObjectEffect.normal_iff.mp rest
    obtain ⟨desc,c,init,inspected⟩ := Flow.ObjectEffect.normal_iff.mp more
    exact ⟨obj,a,name,b,desc,c,expr_iff.mp base,expr_iff.mp index,expr_iff.mp init,
      verification_iff.mp inspected⟩
  · rintro ⟨obj,a,name,b,desc,c,base,index,init,inspected⟩
    exact ⟨obj,a,expr_iff.mpr base,Flow.ObjectEffect.normal_iff.mpr ⟨name,b,expr_iff.mpr index,
      Flow.ObjectEffect.normal_iff.mpr ⟨desc,c,expr_iff.mpr init,verification_iff.mpr inspected⟩⟩⟩

def command (strict helper : Bool) : Statement → Code Unit
  | .declare _ none => .done ()
  | .declare name (some e) | .assign name e => assignName name e
  | .act a => normal (action strict a) fun _ => .done ()
  | .caught required a => catchType required (action strict a)
  | .invocation range _ directive a => assertThrows range (action (strict || directive) a)
  | .deleteTest obj key expected => expect (action strict (.delete obj key)) (boolean expected)
  | .check e => expect (expr e) (boolean true)
  | .same negate left right => comparison negate left right
  | .probe op obj key arg extra => guarded helper (probeArgs op obj key arg extra)
  | .verify obj key expected undo => guarded helper (verifyArgs obj key expected undo)
  | .enumerate x obj name flag => forIn x obj name flag

theorem command_iff :
    Runs sys (command strict helper s) h () t ↔ StatementRule strict helper h s t := by
  cases s with
  | declare name init =>
    cases init with
    | none =>
      rw [command,StatementRule,Runs.done_iff,and_iff_right rfl]
      exact eq_comm
    | some => exact assignName_iff
  | assign => exact assignName_iff
  | act a =>
    rw [command,StatementRule,Flow.ObjectEffect.normal_iff]
    constructor
    · rintro ⟨_,_,ran,done⟩; cases done; exact ⟨_,action_iff.mp ran⟩
    · rintro ⟨_,ok⟩; exact ⟨_,_,action_iff.mpr ok,.done⟩
  | caught => exact catchType_iff
  | invocation range _ directive a =>
    cases range with
    | true =>
      rw [command,StatementRule,range_iff]
      exact exists_congr fun _ => and_congr action_iff Iff.rfl
    | false => exact type_iff.trans action_iff
  | deleteTest => exact expect_iff.trans action_iff
  | check => exact expect_iff.trans expr_iff
  | same => exact comparison_iff
  | probe => exact guarded_iff.trans (and_congr_right fun _ => probeArgs_iff)
  | verify => exact guarded_iff.trans (and_congr_right fun _ => verifyArgs_iff)
  | enumerate => exact forIn_iff

def checked (strict helper : Bool) (s : Statement) : Code Unit :=
  follow (command strict helper s) (inspect fun h => !h.extra.invalid)

theorem checked_iff : Runs sys (checked strict helper s) h () t ↔ Acts strict helper h s t := by
  rw [checked,follow_iff,Acts]
  constructor
  · rintro ⟨_,first,valid⟩
    obtain ⟨clear,rfl⟩ := Flow.ObjectEffect.inspect_iff.mp valid
    exact ⟨command_iff.mp first,by simpa using clear⟩
  · rintro ⟨ran,clear⟩
    exact ⟨_,command_iff.mpr ran,Flow.ObjectEffect.inspect_iff.mpr ⟨by rw [clear]; rfl,rfl⟩⟩

theorem one_iff :
    Flow.VM.Trace expansion (Flow.VM.start (checked strict helper s) h)
      (Flow.VM.start (.done ()) t) ↔ step strict helper h s = some t :=
  Flow.VM.execution_iff.trans (checked_iff.trans DescriptorScripts.step_iff.symm)

theorem invalid_callback (invalid : t.extra.invalid = true) :
    ¬ Runs sys (checked strict helper s) h () t := by
  intro ok
  have clean := (checked_iff.mp ok).2
  rw [invalid] at clean
  cases clean

theorem helper_required {op obj index arg extra} :
    ¬ Runs sys (checked strict false (.probe op obj index arg extra)) h () t :=
  fun run => by cases (checked_iff.mp run).1.1

theorem verify_required :
    ¬ Runs sys (checked strict false (.verify target key expected undo)) h () t :=
  fun run => by cases (checked_iff.mp run).1.1

end JsProof.Test262.Descriptors
