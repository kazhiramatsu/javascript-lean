import FlowJumpBlockRun

/-!
Derive the projected poststate from execution, with no independent
candidate and no assumptions on skipped numeric literals. The first
counter is one at each reachable early-return test.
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
variable {s t : Store} {x y : CodeBlock} {a b : Act} {r : TryFlow.Result Atom}
  {p : JumpBlock.Program} {f : Form} {enabled : Bool} {v : Nat} {k : Key}

def entry (enabled : Bool) (child : Option Nested) :=
  let s := initial .procedure enabled child.isSome
  {s with scope := s.scope.enter}

def bumped (s : Store) (k : Key) := (s.inspect k).set k 1

def continuation (s : Store) (first : Option JumpBlock.Out) (second : Act) (target : Option Bool) :=
  let middle : Act := match target with
    | none => JumpBlock.jump (some outerName)
    | some localBreak =>
      JumpBlock.doZero innerName
        (JumpBlock.follow (JumpBlock.label "LABEL_IN_NESTED" (JumpBlock.increase .xx))
          (JumpBlock.follow second
            (JumpBlock.follow (JumpBlock.jump (some (if localBreak then innerName else outerName)))
              (JumpBlock.label "LABEL_IN_NESTED_2" (JumpBlock.increase .yy)))))
  let body := JumpBlock.follow (JumpBlock.label "LABEL_IN" (JumpBlock.increase .x))
    (JumpBlock.follow (fun _ => first)
      (JumpBlock.follow middle (JumpBlock.label "LABEL_IN_2" (JumpBlock.increase .y))))
  let primary := JumpBlock.doZero outerName
    (JumpBlock.around (JumpBlock.follow body JumpBlock.declaration))
  JumpBlock.call (JumpBlock.follow primary (JumpBlock.follow JumpBlock.another TryFlow.empty)) s

theorem evaluate (enabled : Bool) (n : Nat) (child : Option Nested) :
    JumpBlock.execute enabled (.called n child) =
      let x := bumped (entry enabled child) .x
      continuation (initial .procedure enabled child.isSome)
        (JumpBlock.maybeReturn .x n x)
        (fun s => child.bind fun sub => JumpBlock.maybeReturn .xx sub.returnsAt s)
        (child.map Nested.localBreak) := by
  cases child <;> rfl

theorem test_at_one {k : Key} (n : Nat) (val : s.data.read k = 1) :
    JumpBlock.maybeReturn k n s =
      if n ≤ 2^53 then
        some ((if 1 = n then .returned .undef else .normal (some .undef)),s.inspect k)
      else none := by
  rw [JumpBlock.maybeReturn,val]
  by_cases safe : n ≤ 2^53
  · have both : 1 ≤ 2^53 ∧ n ≤ 2^53 := ⟨by decide,safe⟩
    rw [guard,ite_eq_left both,ite_eq_left safe]
    by_cases yes : 1 = n
    · rw [ite_eq_left yes,ite_eq_left yes];rfl
    · rw [ite_eq_right yes,ite_eq_right yes];rfl
  · rw [guard,ite_eq_right (fun h => safe h.2),ite_eq_right safe];rfl

def initialCall (enabled : Bool) (child : Option Nested) :=
  (bumped (entry enabled child) .x).inspect .x

def withSecond (enabled : Bool) (child : Nested) (answer : Option JumpBlock.Out) :=
  let first := some (TryFlow.Result.normal (some Atom.undef),initialCall enabled (some child))
  continuation (initial .procedure enabled true) first (fun _ => answer) (some child.localBreak)

theorem second_test (enabled : Bool) (child : Nested) :
    let s := initial .procedure enabled true
    let first := some (TryFlow.Result.normal (some Atom.undef),initialCall enabled (some child))
    continuation s first (JumpBlock.maybeReturn .xx child.returnsAt) (some child.localBreak) =
      withSecond enabled child (JumpBlock.maybeReturn .xx child.returnsAt
        (bumped (initialCall enabled (some child)) .xx)) := by
  rfl

theorem called_result (enabled : Bool) (n : Nat) (child : Option Nested)
    (hit : JumpBlock.execute enabled (.called n child) = some (r,t)) :
    r = .normal (some .undef) ∧ t = projected enabled (.called n child) := by
  rw [evaluate] at hit
  dsimp only at hit
  have x : (bumped (entry enabled child) .x).data.read .x = 1 := rfl
  rw [test_at_one n x] at hit
  by_cases small : n ≤ 2^53
  · rw [ite_eq_left small] at hit
    unfold projected
    dsimp only
    by_cases ret : 1 = n
    · rw [ite_eq_left ret] at hit ⊢
      cases child <;> cases hit <;> exact ⟨rfl,rfl⟩
    rw [ite_eq_right ret] at hit ⊢
    cases child with
    | none => cases hit;exact ⟨rfl,rfl⟩
    | some child =>
      change continuation (initial .procedure enabled true)
        (some (.normal (some .undef),initialCall enabled (some child)))
        (JumpBlock.maybeReturn .xx child.returnsAt) (some child.localBreak) = _ at hit
      rw [second_test] at hit
      have xx : (bumped (initialCall enabled (some child)) .xx).data.read .xx = 1 := rfl
      rw [test_at_one child.returnsAt xx] at hit
      by_cases less : child.returnsAt ≤ 2^53
      · rw [ite_eq_left less] at hit
        dsimp only
        by_cases ret2 : 1 = child.returnsAt
        · rw [ite_eq_left ret2] at hit ⊢
          cases hit;exact ⟨rfl,rfl⟩
        rw [ite_eq_right ret2] at hit ⊢
        obtain ⟨_,localBreak⟩ := child
        cases localBreak <;> cases enabled <;> cases hit <;> exact ⟨rfl,rfl⟩
      · rw [ite_eq_right less] at hit; cases hit
  · rw [ite_eq_right small] at hit
    cases child <;> cases hit

theorem global_result (enabled : Bool) (n dead : Nat)
    (hit : JumpBlock.execute enabled (.global n dead) = some (r,t)) :
    r = .normal (some .undef) ∧ t = projected enabled (.global n dead) := by
  by_cases small : n ≤ 2^53
  · have eq := Option.some.inj (hit.symm.trans (JumpBlock.abrupt_global enabled n dead small))
    exact Prod.mk.inj eq
  · have misses (s : Store) : JumpBlock.prelude (.global n dead) s = none := by
      rw [JumpBlock.prelude,JumpBlock.follow,JumpBlock.label,TryFlow.withLabel,JumpBlock.set,
        guard,ite_eq_right small]
      rfl
    let start := initial .script enabled false
    let source := {start with scope := start.scope.enter}
    let resume := fun ans : Option JumpBlock.Out =>
      let lead := JumpBlock.doZero outerName
        (JumpBlock.around (JumpBlock.follow (fun _ => ans) JumpBlock.declaration))
      JumpBlock.follow lead (JumpBlock.follow JumpBlock.another TryFlow.empty) start
    change resume (JumpBlock.prelude (.global n dead) source) = some (r,t) at hit
    rw [misses] at hit
    cases hit

theorem canonical (path : Trace (run f) (start f enabled) r t) :
    r = .normal (some .undef) ∧ t = projected enabled f := by
  have hit := run_iff.mp path
  cases f with
  | global n dead => exact global_result _ n dead hit
  | called n child => exact called_result _ n child hit

end JsProof.Test262.JumpBlockComposition
