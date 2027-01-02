import FlowClassFactoryMember
import Test262StringFactoryBody

/-! Dynamic methods capture their behavior by identity. The receiver is not fixed until the method is invoked. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringFactory.FactoryFlow
open Objects
open Values (Datum)
open Flow (Runs)
open Flow.Linear (machine)
open StringScripts (World getter)
open StringScripts.StringFlow (V allocate)
open StringCalls (remember)

abbrev Code := Flow.Linear.Code Frame

def scope : Flow.Linear.Cell Frame StringCoercion.Frame where
  get f := f.scope
  put f u := ⟨u,f.closures⟩
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def heap : Flow.Linear.Cell Frame World where
  get f := f.scope.heap
  put := Frame.next
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def evaluate (arg : Datum) : Expr → Code V
  | .simple x => scope.embed (StringMember.MemberFlow.evaluate x)
  | .parameter => .done (.primitive arg)
  | .dynamic c =>
      (heap.embed (allocate {})).bind fun fn =>
      .read fun f => .write ⟨f.scope,(fn,c) :: f.closures⟩ (.done (.object fn))

theorem evaluate_iff {arg x f v u} :
    Runs machine (evaluate arg x) f v u ↔ Initialized f arg x v u := by
  cases x with
  | simple x =>
    rw [evaluate,scope.frame]
    constructor
    · rintro ⟨t,run,rfl⟩
      exact .simple (StringMember.MemberFlow.evaluate_iff.mp run)
    intro ok
    cases ok with
    | simple seen => exact ⟨_,StringMember.MemberFlow.evaluate_iff.mpr seen,rfl⟩
  | parameter =>
    constructor
    · intro h; cases h; exact .parameter
    intro h; cases h; exact .done
  | dynamic c =>
    rw [evaluate,Runs.bind_iff]
    constructor
    · rintro ⟨fn,_,made,next⟩
      obtain ⟨h,allocated,rfl⟩ := heap.frame.mp made
      have eq : f.scope.heap.allocate {} = (fn,h) := Option.some.inj (Flow.Linear.runs_iff.mp allocated)
      rw [Runs.read_iff,Runs.write_iff] at next
      cases next
      cases eq
      exact .dynamic rfl (f.scope.heap.allocate_fresh {})
    intro ok
    cases ok with
    | dynamic alloc _ =>
      cases alloc
      exact ⟨_,_,heap.frame.mpr ⟨_,Flow.Linear.runs_iff.mpr rfl,rfl⟩,.read (.write .done)⟩

theorem initialized_iff {f arg x v t} : init f arg x = some (v,t) ↔ Initialized f arg x v t := by
  refine ⟨initialized,?_⟩
  intro ok
  cases ok with
  | simple hit => rw [init,StringMember.MemberFlow.evaluated_iff.mpr hit]; rfl
  | parameter => rfl
  | dynamic alloc _ => cases alloc; rfl

end JsProof.Test262.StringFactory.FactoryFlow
