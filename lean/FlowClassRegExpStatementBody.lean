import FlowClassRegExpStatementLiteral

/-! The nonempty literal supersedes any prior value. The full reply is the
    actual literal reference together with exactly the resulting scope. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpStatement.StatementFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch isolate)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V allocate fire fires)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringFlags (Realm)
open RegExpModifier (initial createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff)
open RegExpContext.ContextFlow (heapCell Plan)
open Flow.Linear (Cell)
open ReturnFlowComposition (follow follow_eq)

theorem body_iff {strict p h answer t} :
    Runs machine (body strict p) h answer t ↔
    ∃ q i, createRx ⟨state h.heap p.first,h.scope⟩ p.literal = some (q,i,t) ∧
      answer = produced i := by
  rw [body,follow,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,before,after⟩
    obtain ⟨rfl,rfl⟩ := first_iff.mp before
    obtain ⟨_,_,expr,done⟩ := Runs.bind_iff.mp after
    obtain ⟨q,i,alloc,rfl⟩ := literal_iff.mp expr
    cases done
    exact ⟨q,i,alloc,wins _ _⟩
  rintro ⟨q,i,alloc,rfl⟩
  refine ⟨_,_,first_iff.mpr ⟨rfl,rfl⟩,?_⟩
  exact .bind (literal_iff.mpr ⟨q,i,alloc,rfl⟩) (Runs.done_iff.mpr ⟨wins _ _,rfl⟩)

def execute (strict : Bool) (p : Program) : Plan RValue :=
  (heapCell.embed (setup p.first)).bind fun _ => body strict p

theorem execute_iff {strict p h answer t} :
    Runs machine (execute strict p) ⟨h,{}⟩ answer t ↔
    ∃ i, run h p = some (i,t) ∧ answer = produced i := by
  rw [execute,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,decl,rest⟩
    obtain ⟨u,made,rfl⟩ := heapCell.frame.mp decl
    obtain ⟨q,i,alloc,rfl⟩ := body_iff.mp rest
    exact ⟨i,Assign.bind_some_iff.mpr ⟨u,setup_iff.mp made,
      Assign.bind_some_iff.mpr ⟨(q,i,t),alloc,rfl⟩⟩,rfl⟩
  rintro ⟨i,hit,rfl⟩
  obtain ⟨u,decl,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨⟨q,j,r⟩,alloc,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  exact ⟨_,_,heapCell.frame.mpr ⟨u,setup_iff.mpr decl,rfl⟩,body_iff.mpr ⟨q,i,alloc,rfl⟩⟩

end JsProof.Test262.RegExpStatement.StatementFlow
