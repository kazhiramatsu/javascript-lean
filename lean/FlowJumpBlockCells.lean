import FlowJumpRouteLoop
import Test262JumpBlock

/-!
Counter reads and writes have distinct events. A return tests the
value after the increment. The previous value is returned by postfix
increment even when its result is later discarded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpBlockComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open JumpGroup (Atom successor)
open JumpBlock (Store Scope Home Alias Form Nested Numbers Act instantiate extra
  initial projected innerName outerName)
abbrev CodeBlock := Block Store Atom
abbrev Key := JumpBlock.Name
variable {s t : Store} {x y : CodeBlock} {a b : Act} {r : TryFlow.Result Atom}
  {p : JumpBlock.Program} {f : Form} {enabled : Bool} {v : Nat} {k : Key}

def read (k : Key) : Code Store Nat :=
  .read fun s => .write (s.inspect k) (.done (s.data.read k))

def put (k : Key) (n : Nat) : Code Store Unit :=
  .read fun s => .write (s.set k n) (.done ())

theorem read_eq (k s) : effect (read k) s = some (s.data.read k,s.inspect k) := rfl
theorem put_eq (k n s) : effect (put k n) s = some ((),s.set k n) := rfl

def increase (k : Key) : CodeBlock :=
  (read k).bind fun v => fetch (successor v) fun n =>
    (put k n).bind fun _ => .done (.normal (some (.number v)))

theorem increase_eq (k) : Implements (increase k) (JumpBlock.increase k) := by
  intro s
  rw [increase,sequence,read_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.lookup,JumpBlock.increase]
  apply continue_eq
  intro n; rfl

theorem increased (hit : Trace (increase k) s r t) :
    r = .normal (some (.number (s.data.read k))) ∧
    t = (s.inspect k).set k (s.data.read k+1) ∧ s.data.read k+1 ≤ 2^53 := by
  rw [Trace,trace_iff,increase_eq,JumpBlock.increase] at hit
  obtain ⟨n,next,done⟩ := GeneratorMeta.unpack hit
  obtain ⟨ok,rfl⟩ := JumpGroup.successor_iff.mp next
  cases done;exact ⟨rfl,rfl,ok⟩

def set (k : Key) (n : Nat) (decl : Bool) : CodeBlock :=
  require (n ≤ 2^53)
    ((put k n).bind fun _ => .done (.normal (if decl then none else some (.number n))))

theorem set_eq (k n decl) : Implements (set k n decl) (JumpBlock.set k n decl) := by
  intro s
  rw [set,require_eq,JumpBlock.set];rfl

def early (k : Key) (n : Nat) : CodeBlock :=
  (read k).bind fun v =>
    require (v ≤ 2^53 ∧ n ≤ 2^53)
      (if v = n then .done (.returned .undef) else .done (.normal (some .undef)))

theorem early_eq (k n) : Implements (early k n) (JumpBlock.maybeReturn k n) := by
  intro s
  rw [early,sequence,read_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [require_eq,JumpBlock.maybeReturn]
  apply continue_eq
  intro u
  by_cases h : s.data.read k = n
  · rw [ite_eq_left h,ite_eq_left h];rfl
  · rw [ite_eq_right h,ite_eq_right h];rfl

def jump (target : Option String) : CodeBlock := .done (.stop target none)

theorem jump_eq (target) : Implements (jump target) (JumpBlock.jump target) := fun _ => rfl

theorem followed (first : Implements x a) (second : Implements y b) :
    Implements (follow x y) (JumpBlock.follow a b) := by
  intro s
  rw [TryFlowComposition.follow_eq first second,TryFlowComposition.append,JumpBlock.follow]
  apply continue_eq
  rintro ⟨u,t⟩
  cases u with
  | normal slot => cases slot <;> rfl
  | _ => rfl

end JsProof.Test262.JumpBlockComposition
