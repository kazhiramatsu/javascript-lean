import FlowModuleAsyncHandler

/-! Sequential statements pass the actual post-await state to the right
operand. Rejected completions bypass the operand and preserve the reason.
Declarations are instantiated on entry by the original module layout. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleAsyncComposition
open ModuleAsync (World V Outcome Reaction Job normal)
open Flow.Linear (Code effect store store_bind store_then store_read store_write store_fetch
  store_test fetch insist update_eq)

abbrev Body := ModuleAsync.Program

def compile : Body → Term
  | .skip | .function .. | .declare _ none => .done normal
  | .seq a b => proceed (compile a) (fun _ => compile b)
  | .declare x (some arg) | .assign x arg => assign x arg
  | .expr e => evaluate e
  | .edit x change => (applyEdit x change).bind fun _ => .done normal
  | .observe eq a b => observe eq a b
  | .done msg => .read fun s => .write (ModuleAsync.report s msg.isSome) (.done normal)
  | .branch cond yes no =>
    proceed (evaluate cond) fun v => if v.truth then compile yes else compile no
  | .attempt body x handler => recover (compile body) x (compile handler)

theorem compile_eq (body : Body) (s : World) :
    effect (compile body) s = ModuleAsync.run body s := by
  induction body generalizing s with
  | skip | function | done => rfl
  | seq a b left right =>
    rw [compile,ModuleAsync.run,← left]
    exact proceed_eq (fun _ => right) _
  | declare x opt =>
    cases opt with
    | none => rfl
    | some => exact assign_eq ..
  | assign => exact assign_eq ..
  | expr => exact evaluate_eq ..
  | edit =>
    rw [compile,Flow.Linear.resume,edit_eq,ModuleAsync.run]; rfl
  | observe => exact observe_eq ..
  | branch cond yes no a b =>
    rw [compile,ModuleAsync.run,← evaluate_eq]
    apply proceed_eq
    intro v t
    cases v.truth with
    | true => exact a _
    | false => exact b _
  | attempt body x handler a b =>
    rw [compile,ModuleAsync.run,recover_eq _ _ _ b,a]

def Segment (body : Body) (s : World) (r : Outcome) (t : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile body) s)
    (Flow.VM.start (.done r) t)

variable {a b : Body} {s t : World} {r : Outcome}

theorem segment_iff : Segment a s r t ↔ ModuleAsync.run a s = some (r,t) := by
  rw [Segment,Flow.Linear.trace_iff,compile_eq]

theorem append :
    Segment (.seq a b) s r t ↔
      (∃ v, r = .rejected v ∧ Segment a s r t) ∨
      ∃ v u, Segment a s (.fulfilled v) u ∧ Segment b u r t := by
  rw [Segment,Flow.VM.execution_iff,compile,proceed,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨result,u,ran,next⟩
    cases result with
    | fulfilled v => exact .inr ⟨v,u,Flow.VM.execution_iff.mpr ran,Flow.VM.execution_iff.mpr next⟩
    | rejected v =>
      cases next
      exact .inl ⟨v,rfl,Flow.VM.execution_iff.mpr ran⟩
  · rintro (⟨v,rfl,ran⟩|⟨v,u,ran,next⟩)
    · exact ⟨_,_,Flow.VM.execution_iff.mp ran,.done⟩
    · exact ⟨_,_,Flow.VM.execution_iff.mp ran,Flow.VM.execution_iff.mp next⟩

end JsProof.Test262.ModuleAsyncComposition
