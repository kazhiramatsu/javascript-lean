import Test262DateHintMutableWrites
import ObjectLooseNumber

/-! Statement effects thread the actual post-state, including every
new function object, prototype write and caught TypeError. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.DateHintMutable
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V flag str)
open DateHintRealm (symbol fn)
open Dates.CallNow (Reading)

inductive Command where
  | call (row : Row)
  | write (text : Bool) (value : Rhs)
  | equal (right : Number) (expected : Bool)
  deriving Lean.ToExpr

def step (s : State) : Command → Option State
  | .call r => invoke s r
  | .write text rhs => write s text rhs
  | .equal right b => do
    let (result,h) ← LooseNumber.run (exotic s) symbol s.heap s.receiver right
    guard (same (.flag result) (.flag b))
    return {s with heap:=h}

inductive Step (s : State) : Command → State → Prop where
  | call : Invoked s r t → Step s (.call r) t
  | write : Written s text rhs t → Step s (.write text rhs) t
  | equal : LooseNumber.Steps (exotic s) symbol s.heap s.receiver n x h →
      Harness.Returns (some true) (.flag x) (.flag b) →
      Step s (.equal n b) {s with heap:=h}

theorem stepped {s c t} (ok : step s c = some t) : Step s c t := by
  cases c with
  | call => exact .call (invoked ok)
  | write => exact .write (written ok)
  | equal =>
    rw [step] at ok
    obtain ⟨⟨x,h⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,same,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact .equal (LooseNumber.run_iff.mp got) (sameResult (guarded same))

def run (s : State) : List Command → Option State
  | [] => some s
  | c::cs => (step s c).bind fun t => run t cs

inductive History : State → List Command → State → Prop where
  | done : History s [] s
  | next : Step s c m → History m cs t → History s (c::cs) t

theorem history {s cs t} (ok : run s cs = some t) : History s cs t := by
  induction cs generalizing s with
  | nil => cases ok; exact .done
  | cons c cs ih =>
    rw [run] at ok
    obtain ⟨m,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped first) (ih rest)

end JsProof.Test262.DateHintMutable
