import FlowClassStringScopeCall
import Test262StringMember

/-! Separate data values, fresh conversion closures and intrinsic method reads. Assignment and literal definitions can share this initializer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMember.MemberFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine)
open StringCoercion (Frame)
open StringCoercion.ScopeFlow (heap Code)
open StringMethodLoan.LoanFlow (resolve resolve_iff resolved_iff lookup_effect)
open StringCalls (origin)
open StringAbrupt (site)
open StringScripts.StringFlow (V allocate)

def evaluate : Init → Code V
  | .constant d => .done (.primitive d)
  | .action b =>
    (heap.embed (allocate {})).bind fun fn =>
      .read fun f => .write ⟨f.heap,(fn,b) :: f.methods⟩ (.done (.object fn))
  | .intrinsic m =>
    (heap.embed (resolve (site m) (.object origin))).bind fun _ =>
      .done (site m).value

theorem evaluate_iff {f x v u} :
    Runs machine (evaluate x) f v u ↔ Evaluated f x v u := by
  cases x with
  | constant d =>
    constructor
    · intro h; cases h; exact .constant
    intro h; cases h; exact .done
  | action b =>
    rw [evaluate,Runs.bind_iff]
    constructor
    · rintro ⟨fn,_,made,next⟩
      obtain ⟨h,allocated,rfl⟩ := heap.frame.mp made
      change Runs machine (allocate {}) f.heap fn h at allocated
      have eq : f.heap.allocate {} = (fn,h) := Option.some.inj (Flow.Linear.runs_iff.mp allocated)
      rw [Runs.read_iff,Runs.write_iff] at next
      cases next
      cases eq
      exact .action rfl (f.heap.allocate_fresh {})
    intro ok
    cases ok with
    | action alloc _ =>
      cases alloc
      exact ⟨_,_,heap.frame.mpr ⟨_,Flow.Linear.runs_iff.mpr rfl,rfl⟩,.read (.write .done)⟩
  | intrinsic m =>
    rw [evaluate,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,read,next⟩
      obtain ⟨t,run,rfl⟩ := heap.frame.mp read
      cases next
      exact .intrinsic (resolve_iff.mp run)
    intro ok
    cases ok with
    | intrinsic seen => exact ⟨_,_,heap.frame.mpr ⟨_,resolve_iff.mpr seen,rfl⟩,.done⟩

theorem evaluated_iff {f x v u} : eval f x = some (v,u) ↔ Evaluated f x v u := by
  refine ⟨evaluated,?_⟩
  intro ok
  cases ok with
  | constant => rfl
  | action alloc _ => cases alloc; rfl
  | @intrinsic m t read =>
    have hit := Flow.Linear.runs_iff.mp (resolved_iff.mpr read)
    rw [lookup_effect] at hit
    rw [eval,hit]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left rfl]
    rfl

end JsProof.Test262.StringMember.MemberFlow
