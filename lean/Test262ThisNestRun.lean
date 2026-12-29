import Test262ThisNestEffects

/-!
The strict endpoint follows from the source nesting path. The outer receiver has a separate check. In particular an inner directive cannot make an enclosing caller strict. A successful observation counts exactly the harness calls present in the parsed surface.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisNest
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (Store V typeofValue)
open FunctionThis (initial)
open ThisForward (dispatch root Frame)

inductive Program where
  | single (leaf : Closure) (guarded : Bool)
  | nested (outer leaf : Closure) (rhs : Predicate) (finish : Finish)
  deriving Lean.ToExpr

def Program.path : Program → List Closure
  | .single leaf _ => [leaf]
  | .nested outer leaf _ _ => [outer,leaf]

def Program.expected (strict : Bool) : Program → Bool
  | .single _ _ => true
  | .nested outer _ rhs _ => decide (outer.mode strict = rhs.mode)

def Program.count : Program → Nat
  | .single _ guarded => if guarded then 0 else 1
  | .nested _ _ _ finish => finish.count

def execute (strict : Bool) : Program → Option Events
  | .single leaf guarded => do
    let (.normal v,_) ← dispatch (leaf.mode strict) initial .undef .plain | none
    pure (checkOne guarded v)
  | .nested outer leaf rhs finish => do
    let m := outer.mode strict
    let (.normal w,t) ← dispatch m initial .undef .plain | none
    let (.normal v,_) ← dispatch (leaf.mode m) t .undef .plain | none
    pure (observe v w rhs finish)

def result (strict : Bool) : Program → Events
  | .single leaf guarded => checkOne guarded (bare (leaf.mode strict))
  | .nested outer leaf rhs finish =>
    observe (bare (leaf.mode (outer.mode strict))) (bare (outer.mode strict)) rhs finish

theorem deterministic (strict : Bool) (p : Program) : execute strict p = some (result strict p) := by
  cases p with
  | single leaf guarded =>
    rw [execute,(entered ..).1]
    rfl
  | nested outer leaf rhs finish =>
    dsimp only [execute]
    rw [(entered ..).1]
    change (do
      let (.normal v,_) ← dispatch (leaf.mode (outer.mode strict)) initial .undef .plain | none
      pure (observe v (bare (outer.mode strict)) rhs finish)) = _
    rw [(entered ..).1]
    rfl

theorem agrees (strict : Bool) (p : Program) :
    decide ((result strict p).completion = .normal) =
      (effective strict p.path && p.expected strict) := by
  cases p with
  | single leaf guarded =>
    rw [result,first,Program.expected,Bool.and_true]
    rfl
  | nested outer leaf rhs finish => exact both _ _ _ _

def run (strict : Bool) (p : Program) : Option Events := do
  let e ← execute strict p
  if e.completion = .normal then some e else none

structure Runs (strict : Bool) (p : Program) (out : Events) : Prop where
  actual : execute strict p = some out
  finished : out.completion = .normal

theorem run_iff : run strict p = some out ↔ Runs strict p out := by
  constructor
  · intro ok
    obtain ⟨e,call,done⟩ := unpack ok
    split at done
    next yes =>
      cases done
      exact ⟨call,yes⟩
    next => cases done
  · intro ok
    exact repack ok.actual (ite_eq_left ok.finished)

theorem runs_iff (strict : Bool) (p : Program) :
    (∃ out, Runs strict p out) ↔
      (strict = true ∨ ∃ c ∈ p.path, c.directive = true) ∧ p.expected strict = true := by
  rw [← strict_iff,← Bool.and_eq_true,← agrees,decide_eq_true_eq]
  exact ⟨fun ⟨_,run⟩ => (Option.some.inj ((deterministic strict p).symm.trans run.actual))
      ▸ run.finished, fun done => ⟨_,deterministic _ _,done⟩⟩

theorem Runs.frame (ok : Runs strict p out) :
    Frame (effective strict p.path) initial .undef .undef initial ∧
    p.expected strict = true := by
  obtain ⟨mode,expected⟩ := (runs_iff strict p).mp ⟨_,ok⟩
  rw [(strict_iff p.path strict).mpr mode]
  exact ⟨.exactValue,expected⟩

theorem Runs.observed (ok : Runs strict p out) :
    out.checked.length = p.count ∧ out.first = str "undefined" ∧
      (∀ a b test f, p = .nested a b test f → out.second = some test.desired) := by
  obtain ⟨mode,expected⟩ := (runs_iff strict p).mp ⟨_,ok⟩
  have active := (strict_iff p.path strict).mpr mode
  have eq := Option.some.inj (ok.actual.symm.trans (deterministic strict p))
  subst out
  cases p with
  | single leaf guarded =>
    change leaf.mode strict = true at active
    rw [result,active]
    exact ⟨by cases guarded <;> rfl,by cases guarded <;> rfl,by intros;contradiction⟩
  | nested outer leaf rhs finish =>
    change leaf.mode (outer.mode strict) = true at active
    have goal : outer.mode strict = rhs.mode := of_decide_eq_true expected
    rw [result,active,goal]
    exact ⟨(counts rhs finish).1,(counts rhs finish).2.1,by
      rintro _ _ _ _ eq
      cases eq
      exact (counts ..).2.2⟩

end JsProof.Test262.ThisNest
