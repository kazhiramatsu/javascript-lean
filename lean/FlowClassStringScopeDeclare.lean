import FlowClassStringLoan
import FlowClassStringOrderMethods
import Test262StringCoercionScope

/-! The method table belongs to the frame, while each heap update becomes
    visible at the next declaration. A literal first allocates each
    conversion method and then publishes the object under its binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCoercion.ScopeFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine)
open StringMethodLoan (Site)
open StringMethodLoan.LoanFlow (register register_iff borrow borrow_iff resolve_iff)
open StringCalls (Target remember)
open StringCalls.ArgumentFlow (input input_effect)
open StringSplitOrder.OrderFlow (source source_iff)
open StringScripts (World)
open StringScripts.StringFlow (V)

abbrev Code := Flow.Linear.Code Frame

def heap : Flow.Linear.Cell Frame World where
  get f := f.heap
  put f h := ⟨h,f.methods⟩
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def declaration : Decl → Code Unit
  | .bind name x => heap.embed (register name x)
  | .literal name xs => .read fun f =>
    (heap.embed (source f.methods (.object xs))).bind fun p =>
      .read fun u => .write ⟨remember name p.1 u.heap,p.2⟩ (.done ())

theorem declaration_iff {d f u} :
    Runs machine (declaration d) f () u ↔ Declared f d u := by
  cases d with
  | bind name x =>
    rw [declaration,heap.frame]
    constructor
    · rintro ⟨t,run,rfl⟩
      obtain ⟨v,h,read,rfl⟩ := register_iff.mp run
      exact .bind read
    intro hit
    cases hit with
    | bind read => exact ⟨_,register_iff.mpr ⟨_,_,read,rfl⟩,rfl⟩
  | literal name xs =>
    rw [declaration,Runs.read_iff,Runs.bind_iff]
    constructor
    · rintro ⟨⟨v,ms⟩,g,run,next⟩
      obtain ⟨h,loaded,rfl⟩ := heap.frame.mp run
      rw [Runs.read_iff,Runs.write_iff] at next
      cases next
      exact .literal (source_iff.mp loaded)
    intro hit
    cases hit with
    | literal first =>
      exact ⟨(_,_),_,heap.frame.mpr ⟨_,source_iff.mpr first,rfl⟩,.read (.write .done)⟩

abbrev declarations := Flow.Series.compile declaration

theorem declarations_iff {f ds u} :
    Runs machine (declarations ds) f () u ↔ Prepared f ds u := by
  induction ds generalizing f with
  | nil =>
    constructor
    · intro done; cases done; exact .done
    intro done; cases done; exact .done
  | cons d ds ih =>
    rw [declarations,Flow.Series.cons]
    constructor
    · rintro ⟨t,head,tail⟩
      exact .cons (declaration_iff.mp head) (ih.mp tail)
    intro full
    cases full with
    | cons head tail => exact ⟨_,declaration_iff.mpr head,ih.mpr tail⟩

end JsProof.Test262.StringCoercion.ScopeFlow
