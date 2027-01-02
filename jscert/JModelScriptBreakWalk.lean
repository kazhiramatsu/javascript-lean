import Test262LabelBreak
import FlowTryForInWalk
import FlowJumpRoute

/-!
Iterate on the live for-in cursor. Assign the loop variable, read the
object, update the result and propagate a break carrying that value.
The cursor cannot visit the second property once the break is taken.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ScriptBreakWalk
open Test262 Test262.LabelBreak
open GeneratorMeta (num V)
open Flow.Linear (Code effect)
open AnnexEvalComposition (Trace)
open Objects.ForIn (start)
variable {p : LabelBreak.Program} {s t : LabelBreak.State}
    {r : TryFlow.Result V} {names : List Values.Text}

def step (p : LabelBreak.Program) (k : Values.Text) : TryFlowComposition.Block LabelBreak.State V :=
  .read fun old => .write {old with i := some k} <|
    Flow.Linear.fetch (LabelBreak.fetch p k) fun
      | (.normal v,_) =>
        let rhs := if k = key₁ then p.left else p.right
        if v = num rhs then
          .read fun assigned =>
            let n := assigned.result + rhs
            Flow.Linear.insist (valid n) <|
              .write {assigned with result := n} (.done (.stop (some "lbl") (some (num n))))
        else .blocked "unexpected property value"
      | _ => .blocked "property read failed"

theorem step_eq (p : LabelBreak.Program) (k : Values.Text) :
    TryFlowComposition.Implements (step p k) (body p k) := by
  intro s
  rw [step,effect,effect,Flow.Linear.lookup,body]
  cases LabelBreak.fetch p k with
  | none => rfl
  | some pair =>
    obtain ⟨out,u⟩ := pair
    cases out with
    | normal v =>
      dsimp only [Option.bind,Bind.bind]
      unfold guard
      generalize (if k = key₁ then p.left else p.right) = rhs
      by_cases eq : v = num rhs
      · rw [ite_eq_left eq,ite_eq_left eq,effect,Flow.Linear.test]
        rfl
      · rw [ite_eq_right eq,ite_eq_right eq]
        rfl
    | _ => rfl

def visit (p : LabelBreak.Program) :
    Code LabelBreak.State (List Values.Text × TryFlow.Result V) :=
  TryForInComposition.walk (world p) (step p) 5 (start 0) .undef

theorem visit_iff : Trace (visit p) s (names,r) t ↔
    TryForIn.Visit (world p) (body p) (start 0) .undef s ⟨names,r,t⟩ :=
  TryForInComposition.walk_iff (step_eq p) (keys := [key₁,key₂]) rfl

theorem first_only (bound : p.offset + p.left ≤ 2^53) :
    Trace (visit p) (before p) (names,r) t ↔
      names = [key₁] ∧ r = .stop (some "lbl") (some (num (p.offset+p.left))) ∧
      t = after p := by
  rw [visit_iff]
  constructor
  · intro h
    obtain ⟨seen,done,_⟩ := no_later (walk p) (first_break bound) h
    exact ⟨seen,congrArg Prod.fst done,congrArg Prod.snd done⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact (exactly_one bound).1

end JsProof.JSCert.Registered.ScriptBreakWalk
