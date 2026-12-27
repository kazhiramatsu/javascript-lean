import Test262RegexpFlagsInvocation

/-! Keep the receiver identity between all assignments and observations.
Earlier getter calls, fresh allocations, log writes and exceptions feed
the next step. Empty scripts and setup-only scripts have no proof. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegexpFlags
open Objects
open RegExpFlags (Flag)

inductive Command where
  | capture
  | bind (entries : Entries)
  | assign (flag : Flag) (value : Expr)
  | check (input : Input) (expected : Expected)
  deriving Repr, Lean.ToExpr

def step (h : World) : Command → Option World
  | .capture => capture h
  | .bind entries => do
    let (.object i,t) ← expr h (.ordinary entries) | none
    return {t with extra.receiver := some i}
  | .assign f arg => assign h f arg
  | .check input test => do
    let out ← invoke h input
    if observe out test && decide (out.2.extra.emitted.length ≤ 9007199254740991)
    then return out.2 else none

inductive Step (h : World) : Command → World → Prop where
  | capture : Captured h t → Step h .capture t
  | bind : Evaluated h (.ordinary entries) (.object i) t →
      Step h (.bind entries) {t with extra.receiver := some i}
  | assign : Assigned h f arg t → Step h (.assign f arg) t
  | check : Invoked h input out → Observed out test → out.2.extra.emitted.length ≤ 9007199254740991 →
      Step h (.check input test) out.2

theorem stepped (hit : step h cmd = some t) : Step h cmd t := by
  cases cmd with
  | capture => exact .capture (captured hit)
  | bind =>
    obtain ⟨out,make,done⟩ := Assign.bind_some_iff.mp hit
    split at done
    next => cases done; exact .bind (evaluated make)
    next => cases done
  | assign => exact .assign (assigned hit)
  | check =>
    obtain ⟨out,ran,done⟩ := Assign.bind_some_iff.mp hit
    split at done
    next yes =>
      cases done
      obtain ⟨ok,bound⟩ := (Bool.and_eq_true ..).mp yes
      exact .check (invoked ran) (observed ok) (of_decide_eq_true bound)
    next => cases done

abbrev Program := List Command

def run : Program → World → Option World
  | [],h => some h
  | cmd :: rest,h => do run rest (← step h cmd)

inductive Runs : Program → World → World → Prop where
  | nil : Runs [] h h
  | cons : Step h cmd t → Runs rest t u → Runs (cmd :: rest) h u

theorem runs (ok : run p h = some u) : Runs p h u := by
  induction p generalizing h with
  | nil => cases ok; exact .nil
  | cons _ _ ih =>
    obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (stepped first) (ih rest)

def tested : Command → Bool
  | .check .. => true
  | _ => false

def check (p : Program) := p.any tested && (run p initial).isSome
def Verified (p : Program) := p.any tested = true ∧ ∃ u, Runs p initial u

theorem verified (hit : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true] at hit
  refine ⟨hit.1,?_⟩
  cases eq : run p initial with
  | none => rw [eq] at hit; cases hit.2
  | some u => exact ⟨u,runs eq⟩

end JsProof.Test262.RegexpFlags
