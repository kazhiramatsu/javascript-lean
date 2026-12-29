import Test262AnnexBarrierCells
import Test262AnnexBarrierAssertions

/-!
Read the variable outside each enclosing statement before and after the nested declaration. For the anonymous wrapper the last state is observed immediately before returning undefined. Caller-only cells never escape into the projected global object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexBarrier
open Values (Text)
open GeneratorMeta (key ascii num str unpack repack)
open AnnexEval (V State Home Name Form Literal Block enter allocate get)
open ScopeEval (allowed)
open AnnexProperty (permit)

inductive Plan where
  | missing
  | updated (result : Literal)
  deriving Lean.ToExpr

def Plan.before : Plan → List Assertion
  | .missing => [.referenceError,.typeMissing]
  | .updated _ => [.compare .identity .undef]

def Plan.after : Plan → List Assertion
  | .missing => [.referenceError,.typeMissing]
  | .updated v => [.compare .functionType (.text (ascii "function")),.compare .call v]

def Plan.count (plan : Plan) := plan.before.length + plan.after.length

structure Program where
  home : Home
  scope : Scope
  block : Block
  plan : Plan
  deriving Lean.ToExpr

def run (p : Program) : Option State := do
  let s ← prepare p.home p.scope.path p.block.form {}
  let u ← observe p.home p.plan.before s
  let v ← enterBlock p.home p.scope.path p.block u
  observe p.home p.plan.after v

structure Run (p : Program) (s u v t : State) : Prop where
  init : AnnexEval.Aliases .absent p.home false (names p.scope.path p.block.form) {} s
  before : Observes p.home p.plan.before s u
  context : Surrounds p.scope p.scope.bound p.scope.control
  action : Entered p.home p.scope.path p.block u v
  after : Observes p.home p.plan.after v t

def Runs (p : Program) (t : State) := ∃ s u v, Run p s u v t

theorem run_iff : run p = some t ↔ Runs p t := by
  constructor
  · intro ok
    obtain ⟨s,setup,ok⟩ := unpack ok
    obtain ⟨u,before,ok⟩ := unpack ok
    obtain ⟨v,transfer,after⟩ := unpack ok
    exact ⟨s,u,v,prepare_iff.mp setup,observe_iff.mp before,surrounds _,
      enter_iff.mp transfer,observe_iff.mp after⟩
  · rintro ⟨s,u,v,done⟩
    exact repack (prepare_iff.mpr done.init) (repack (observe_iff.mpr done.before)
      (repack (enter_iff.mpr done.action) (observe_iff.mpr done.after)))

theorem Run.count (done : Run p s u v t) : t.checked = p.plan.count := by
  have post := congrArg State.checked done.after.frame
  have pre := congrArg State.checked done.before.frame
  dsimp only at post pre
  rw [post,done.action.checked,pre,done.init.count,Nat.zero_add]
  rfl

theorem Observes.kept (seen : Observes home as s t) (cell : Cell home x s v) :
    Cell home x t v := by
  rw [seen.frame]
  cases home <;> exact cell

theorem Run.initial (done : Run p s u v t) (x : Name) :
    Cell p.home x u (if x ∈ names p.scope.path p.block.form then some .undef else none) :=
  done.before.kept (prepared (prepare_iff.mpr done.init) x)

theorem Run.alternate (done : Run p s u v t) :
    Cell p.home .alternate t
      (if Name.alternate ∈ p.block.form.declarations then some .undef else none) := by
  have retained := done.after.kept ((done.initial .alternate).alternate done.action)
  by_cases mem : Name.alternate ∈ p.block.form.declarations
  · rw [ite_eq_left mem]
    rw [ite_eq_left (alternate_iff.mpr mem)] at retained
    exact retained
  · rw [ite_eq_right mem]
    rw [ite_eq_right (fun h => mem (alternate_iff.mp h))] at retained
    exact retained

theorem Run.hidden (done : Run p s u v t) (blocked : p.scope ≠ .simple) :
    Cell p.home .f s none ∧ Cell p.home .f t none ∧
    t.globals = s.globals ∧ t.locals = s.locals ∧
    AnnexEval.invoke v (enter u p.block.result).localF = some p.block.result.value := by
  have no : ¬ Eligible p.scope.path .f := fun ok => blocked ((eligible_main _).mp ok)
  have init := prepared (prepare_iff.mpr done.init) .f
  rw [ite_eq_right (fun hit => no (main_iff.mp hit))] at init
  obtain ⟨globals,locals,_⟩ := done.action.framed no
  have g : t.globals = s.globals := by rw [done.after.frame];dsimp only;rw [globals,done.before.frame]
  have l : t.locals = s.locals := by rw [done.after.frame];dsimp only;rw [locals,done.before.frame]
  refine ⟨init,?_,g,l,done.action.call⟩
  unfold Cell
  rw [g,l]
  exact init

theorem Run.exposed (done : Run p s u v t) (simple : p.scope = .simple) :
    Cell p.home .f s (some .undef) ∧
    Cell p.home .f t (some (enter u p.block.result).localF) ∧
    AnnexEval.invoke t (enter u p.block.result).localF = some p.block.result.value := by
  have yes := (eligible_main _).mpr simple
  have init := prepared (prepare_iff.mpr done.init) .f
  rw [ite_eq_left (main_iff.mpr yes)] at init
  refine ⟨init,done.after.kept ((done.before.kept init).published done.action yes),?_⟩
  rw [done.after.frame]
  exact done.action.call

theorem Runs.unique (left : Runs p t) (right : Runs p v) : t = v :=
  Option.some.inj ((run_iff.mpr left).symm.trans (run_iff.mpr right))

end JsProof.Test262.AnnexBarrier
