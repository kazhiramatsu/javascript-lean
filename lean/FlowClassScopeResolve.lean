import FlowClassScopeSlots
import Test262PrivateScopeInvoke

/-!
Lexical resolution stops at the nearest declaration. This chooses the
owner independently of the dynamic receiver supplied by call, by an
arrow's lexical this, by an explicit binding, or by a positional argument.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ScopeFlow
open Values Objects PrivateScope
open Flow (Runs)
open ClassFlow (ProgramStep)
open Flow.Effect (Implements)

variable {h t : Store} {fs : Functions} {self : ObjectId} {args : List Objects.Value}

def resolveName (label : String) : List Scope → ProgramStep Binding
  | [] => .blocked "undeclared private name"
  | frame::outer =>
    .read fun _ =>
      if declares frame.entries label then .done (frame.binding label)
      else resolveName label outer

theorem resolve_name {label : String} {env : List Scope} {b : Binding} :
    Runs (slots fs) (resolveName label env) h b t ↔ Resolves label env b ∧ h = t := by
  induction env with
  | nil =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | cons frame outer ih =>
    rw [resolveName,Runs.read_iff]
    cases matchName : declares frame.entries label with
    | true =>
      rw [ite_eq_left rfl,Runs.done_iff]
      constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨.here matchName,rfl⟩
      · rintro ⟨found,same⟩
        cases found with
        | here => exact ⟨rfl,same⟩
        | outside no => cases matchName.symm.trans no
    | false =>
      rw [ite_eq_right Bool.false_ne_true,ih]
      constructor
      · rintro ⟨found,same⟩; exact ⟨.outside matchName found,same⟩
      · rintro ⟨found,same⟩
        cases found with
        | outside _ step => exact ⟨step,same⟩
        | here yes => cases matchName.symm.trans yes

def request (c : Closure) (self : ObjectId) (args : List Objects.Value) : ProgramStep Request :=
  (resolveName c.body.label c.env).bind fun b =>
  ClassFlow.choose (c.body.target.receiver c.body.capture self args) fun r =>
  ClassFlow.choose (c.body.op.eval args) fun op =>
  if !b.callOnly || op == .call then .done ⟨⟨r,b.owner,c.body.label⟩,op,c.body.returns⟩
  else .blocked "function field used outside call position"

variable {c : Closure} {req : Request} {out : Reply}

theorem request_iff :
    Runs (slots fs) (request c self args) h req t ↔ Prepared c self args req ∧ h = t := by
  rw [request,Runs.bind_iff]
  constructor
  · rintro ⟨b,u,first,tail⟩
    obtain ⟨found,rfl⟩ := resolve_name.mp first
    obtain ⟨r,receiver,rest⟩ := ClassFlow.choose_iff.mp tail
    obtain ⟨op,operand,last⟩ := ClassFlow.choose_iff.mp rest
    split at last
    · rename_i allowed
      obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp last
      exact ⟨.make found receiver operand allowed,rfl⟩
    · cases last
  · rintro ⟨prepared,rfl⟩
    cases prepared with
    | make found receiver operand allowed =>
      refine ⟨_,_,resolve_name.mpr ⟨found,rfl⟩,ClassFlow.choose_iff.mpr
        ⟨_,receiver,ClassFlow.choose_iff.mpr ⟨_,operand,?_⟩⟩⟩
      rw [ite_eq_left allowed]
      exact .done

theorem prepared_iff : Prepared c self args req ↔ c.prepare self args = some req := by
  refine ⟨?_,prepared⟩
  intro ok
  cases ok with
  | make found receiver operand allowed =>
    rw [Closure.prepare,resolves_iff.mpr found,receiver,operand]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left allowed]; rfl

def closure (c : Closure) (self : ObjectId) (args : List Objects.Value) : ProgramStep Reply :=
  (request c self args).bind operate

theorem closure_iff :
    Runs (slots fs) (closure c self args) h out t ↔ Applied c fs h self args out t := by
  rw [closure,Runs.bind_iff]
  constructor
  · rintro ⟨req,u,first,tail⟩
    obtain ⟨ok,rfl⟩ := request_iff.mp first
    exact ⟨req,ok,operation_iff.mp tail⟩
  · rintro ⟨req,ok,step⟩
    exact ⟨req,h,request_iff.mpr ⟨ok,rfl⟩,operation_iff.mpr step⟩

theorem ran_iff :
    Runs (slots fs) (closure c self args) h out t ↔ c.run fs h self args = some (out,t) := by
  rw [closure_iff]
  refine ⟨?_,applied⟩
  rintro ⟨req,chosen,done⟩
  rw [Closure.run,prepared_iff.mp chosen]
  exact executed_iff.mp (operation_iff.mpr done)

end JsProof.Test262.Classes.ScopeFlow
