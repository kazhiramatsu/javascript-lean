import Test262ForInAccumulateGuards

/-!
Three accumulation forms share the same outer operational rules.
A var declared at the head and a predeclared var select the same
binding in this grammar. Both forms retain their distinct source
declarations. Deletion clients include the order-independence result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInAccumulate
open JsProof.Values (Text)
open JsProof.Objects (Heap)
open GeneratorMeta (ascii key str)
open ForOf.Lexical (num)
open ForInReturn (Trace Body Outcome)
open ForInEval (visit State fetch)
open Objects.ForIn (start)

inductive Task where
  | grid (headVar : Bool) (rows : Matrix)
  | constructed (headVar : Bool) (fields : Fields)
  | erasing (plain : Bool)
  deriving Lean.ToExpr

def initial : Task → Option (Heap State)
  | .grid _ rows => some (matrix rows)
  | .constructed _ fields => factoryHeap fields
  | .erasing plain => setup plain

def body : Task → Body State
  | .grid .. => nested
  | .constructed .. => visit 0 true
  | .erasing .. => deleting

structure Program where
  task : Task
  assertions : Guard
  deriving Lean.ToExpr

def execute (p : Program) := do
  let h ← initial p.task
  ForInReturn.run (body p.task) [] 10 .undef h (start 0)

def check (p : Program) :=
  (execute p).any fun r =>
    decide (r.exit = .normal (some (.text r.heap.extra.output))) &&
      Guard.check r.heap.extra.output p.assertions

def Stable : Task → Prop
  | .erasing plain =>
    ∀ outer helper, Remaining (reduced plain {}) [aa] outer →
      Remaining (reduced plain {}) [ba,aa] helper →
      aa :: outer = (final plain {}).keys ∧
      erase (before plain {}) = some (aa :: ba :: helper,reduced plain {}) ∧
      erase (reduced plain (afterFirst {})) = some (aa :: outer,reduced plain (afterFirst {})) ∧
      ForInReturn.run deleting [] 7 .undef (before plain {}) (start 0) = some (final plain {})
  | .constructed _ fields =>
    Objects.ForIn.Walk Objects.ForIn.still (factory fields)
      (start 0) [ascii "prop",ascii "hint",ascii "feat"] (factory fields)
  | .grid _ _ =>
    ∀ k h e t, nested k h = some (e,t) → t.nodes = h.nodes

theorem stable (task : Task) : Stable task := by
  cases task with
  | erasing => exact fun _ _ p q => result_all_orders p q
  | constructed => exact own_first _
  | grid =>
    intro k h e t ran
    obtain ⟨_,_,_,_,_,_,_,_,same,_⟩ := inner ran
    exact same

def Observed (p : Program) :=
  Stable p.task ∧ ∃ h n r, initial p.task = some h ∧ n ≤ 10 ∧
    Trace (body p.task) [] n .undef h (start 0) r ∧ r.keys.Nodup ∧
    r.exit = .normal (some (.text r.heap.extra.output)) ∧
    Guard.Holds r.heap.extra.output p.assertions

theorem check_iff {p : Program} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    rw [check] at ok
    cases ran : execute p with
    | none => rw [ran] at ok; cases ok
    | some r =>
      rw [ran,Option.any,Bool.and_eq_true] at ok
      obtain ⟨h,init,run⟩ := Objects.ForIn.unpack ran
      obtain ⟨n,le,w⟩ := ForInReturn.run_iff.mp run
      exact ⟨stable p.task,h,n,r,init,le,w,w.once,of_decide_eq_true ok.1,guard_iff.mp ok.2⟩
  · rintro ⟨_,h,n,r,init,le,steps,_,exit,passed⟩
    have ran : execute p = some r := by
      rw [execute,init]
      exact ForInReturn.run_iff.mpr ⟨_,le,steps⟩
    rw [check,ran,Option.any,Bool.and_eq_true]
    exact ⟨decide_eq_true exit,guard_iff.mpr passed⟩

theorem erase_check {p q} (ok : Observed ⟨.erasing p,q⟩) :
    Guard.Holds (ascii "aa1ca3") q ∧
    ∀ outer helper, Remaining (reduced p {}) [aa] outer →
      Remaining (reduced p {}) [ba,aa] helper →
      aa :: outer = [aa,ca] ∧ aa :: ba :: helper = [aa,ba,ca] := by
  obtain ⟨_,h,n,r,init,_,w,_,_,assertions⟩ := ok
  change setup p = some h at init
  rw [prepared] at init
  cases init
  obtain ⟨_,_,known⟩ := ForInReturn.run_iff.mp (executed p {})
  have same : r = final p {} := w.deterministic known
  rw [same,emitted p |>.1] at assertions
  refine ⟨assertions,?_⟩
  intro outer helper first second
  obtain ⟨rfl,rfl⟩ := all_orders first second
  exact ⟨rfl,rfl⟩

end JsProof.Test262.ForInAccumulate
