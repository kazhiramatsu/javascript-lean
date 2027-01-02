import FlowJumpRouteLoop
import Test262JumpGroup

/-!
Both numeric and enumeration bodies use the same checked increment.
A continuing jump retains its value and skips a real throwing suffix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpGroupComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open Values (Number Text)
open JumpGroup (Atom Act Inner Numeric Job Form Command successor)
abbrev World := JumpGroup.State
abbrev Index := JumpGroup.Name
abbrev Work := Block World Atom
abbrev Iteration := JumpRoute.Item World Atom
variable {x y : Work} {a b : Act} {ls : List String} {s t : World}
  {r : TryFlow.Result Atom} {n fuel : Nat} {target : String} {msg : Text}
  {c : Command} {p q : JumpGroup.Program}

def bump (name : Index) : Code World Unit :=
  .read fun s => fetch (JumpGroup.read name s) fun n =>
    fetch (successor n) fun next => .write (JumpGroup.write name next s) (.done ())

theorem bump_eq (name s) : store (bump name) s = JumpGroup.bump name s := by
  rw [bump,store_read,JumpGroup.bump]
  apply store_lookup
  intro n
  apply store_lookup
  intro v;rfl

def before : Work :=
  .read fun s => fetch s.i fun old =>
    (bump .i).bind fun _ => .done (.normal (some (.number old)))

theorem before_eq : Implements before JumpGroup.bumpI := by
  intro s
  rw [before,effect,JumpGroup.bumpI]
  apply lookup_eq
  intro n
  rw [sequence,store_effect,bump_eq]
  cases JumpGroup.bump .i s <;> rfl

def count : Work := .read fun s => fetch (successor s.count) fun v =>
  .write {s with count := v} (.done (.normal (some (.number s.count))))

theorem count_eq : Implements count JumpGroup.count := by
  intro s;rw [count,effect,Flow.Linear.lookup,JumpGroup.count];rfl

def resume (target : String) : Work := .done (.next (some target) none)
def stop (target : String) : Work := .done (.stop (some target) none)
def poison (message : Text) : Work := .done (.thrown (.thrownError message))

def branch (name : Index) (n : Nat) (target : String) : Work :=
  .read fun s => fetch (JumpGroup.read name s) fun v =>
    require (v ≤ 2^53 ∧ n ≤ 2^53)
      (if v = n then .done (.next (some target) (some .undef))
       else .done (.normal (some .undef)))

theorem branch_eq (name n target) : Implements (branch name n target) (JumpGroup.branch name n target) := by
  intro s
  rw [branch,effect,JumpGroup.branch]
  apply lookup_eq
  intro v
  rw [require_eq]
  apply continue_eq
  intro _
  by_cases h : v = n
  · rw [ite_eq_left h,ite_eq_left h]; rfl
  · rw [ite_eq_right h,ite_eq_right h];rfl

theorem followed (left : Implements x a) (right : Implements y b) :
    Implements (follow x y) (JumpGroup.sequence a b) := by
  intro s
  rw [TryFlowComposition.follow_eq left right,TryFlowComposition.append,JumpGroup.sequence]
  apply continue_eq
  rintro ⟨out,t⟩
  cases out with
  | normal slot => cases slot <;> rfl
  | _ => rfl

def increment (target : String) (msg : Text) : Work :=
  follow count (follow (resume target) (poison msg))

theorem increment_eq (target msg) : Implements (increment target msg) (JumpGroup.increment target msg) :=
  followed count_eq (followed (fun _ => rfl) (fun _ => rfl))

theorem resumes (known : target ∈ ls) (small : s.count+1 ≤ 2^53) :
    Trace (JumpRoute.adapt ls (increment target msg)) s
      (.next none (some (.number s.count))) {s with count := s.count+1} :=
  trace_iff.mpr ((JumpRoute.adapt_eq (increment_eq target msg) ls s).trans
    (JumpGroup.continues known msg s small))

end JsProof.Test262.JumpGroupComposition
