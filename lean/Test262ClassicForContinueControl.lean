import Test262ClassicForContinueInner

/-!
These bodies always continue at the outer level, possibly by a matching label. The conditional form contributes explicit undefined on both paths of its concluding if. The try/finally form retains the pending continue and the post-finally store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForContinue
open ClassicFor (Execution)
open ClassicForLabel (Falling scan)
open ForOf (Exit Scalar)

inductive Mode where
  | ordinary | labelled | bodyUpdate | cleanup | filtered | conditional
  | nested (limit : Nat)
  deriving Lean.ToExpr, DecidableEq

def labels : Mode → List String
  | .labelled => ["label"]
  | .nested _ => ["outer"]
  | _ => []

def finalize (pending : Exit) (last : Exit × State) : Exit × State :=
  match last.1 with
  | .normal _ => (pending,last.2)
  | other => (other,last.2)

def pushed (s : State) := Completions.Scalar.num (s.callbacks.length+1)

def tryBody (s : State) : Exit × State :=
  let saved := save s
  let pending := (ForOf.Exit.next none none).fill (some (pushed s))
  finalize pending (.normal (some (pushed saved)),mark saved)

theorem cleanup_order (s : State) :
    (tryBody s).1 = .next none (some (pushed s)) ∧
    (tryBody s).2.callbacks =
      s.callbacks ++ [.number s.i.cell.capture,.marked s.i.cell.capture] := by
  refine ⟨rfl,?_⟩
  change (s.callbacks ++ [_]) ++ [_] = _
  rw [List.append_assoc]
  rfl

theorem abrupt_finally (old : Exit) (s : State) (error : ForOf.Fault) :
    finalize old (.raised error,s) = (.raised error,s) := rfl

def odd (s : State) := decide (s.i.value % 2 = 1)

def body (mode : Mode) (s : State) : Exit × State :=
  match mode with
  | .ordinary => (.next none (some (pushed s)),save s)
  | .labelled => (.next (some "label") (some (pushed s)),save s)
  | .bodyUpdate => (.next none (some (.num s.i.value)),{save s with i := s.i.bump})
  | .cleanup => tryBody s
  | .filtered =>
    if odd s then (.next none (some .undef),s) else (.normal (some (pushed s)),save s)
  | .conditional =>
    (if odd s then .next none (some .undef) else .normal (some .undef),save s)
  | .nested limit => nested limit s

def clone (s : State) : State := {s with i := s.i.copy}

def outerIncrement : Mode → State → State
  | .bodyUpdate,s => s
  | _,s => {s with i := s.i.bump}

def outer (mode : Mode) (limit : Nat) : Plan State :=
  ⟨id,clone,fun s => limit - s.i.value,body mode,outerIncrement mode,labels mode⟩

theorem continuing (mode : Mode) (s : State) :
    (body mode s).1.continues (labels mode) = true := by
  cases mode with
  | nested n => exact (escape n s).1
  | filtered | conditional => rw [body];split <;> rfl
  | _ => rfl

theorem advances (mode : Mode) (s : State) :
    (outerIncrement mode (clone (body mode s).2)).i.value = s.i.value+1 := by
  cases mode with
  | nested n =>
    change (nested n s).2.i.value+1 = _
    rw [(escape n s).2]
  | filtered => rw [body];split <;> rfl
  | _ => rfl

theorem decreases (mode : Mode) (limit : Nat) : Falling (outer mode limit).counter := by
  intro s active _
  change limit - (outerIncrement mode (clone (body mode s).2)).i.value + 1 = limit - s.i.value
  rw [advances]
  exact remaining active

theorem complete (mode : Mode) (limit k : Nat) (v : Scalar) (s : State) :
    let r := scan (outer mode limit).counter k v s
    r.tests = k+1 ∧ r.final.phase = .test ∧ r.final.state.i.value = s.i.value+k := by
  induction k generalizing v s with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    have step : ((outer mode limit).counter.body s).1.continues
        (outer mode limit).counter.labels = true := continuing mode s
    dsimp only
    rw [scan]
    dsimp only
    rw [step]
    have prior := ih ((body mode s).1.carried v) (outerIncrement mode (clone (body mode s).2))
    have index := prior.2.2
    rw [advances,Nat.succ_add] at index
    exact ⟨congrArg Nat.succ prior.1,prior.2.1,index⟩

def outcome (mode : Mode) (limit : Nat) := ((outer mode limit).run {}).final

theorem executed (mode : Mode) (limit : Nat) :
    Execution (outer mode limit).loop (labels mode) (limit+1) {} (outcome mode limit) ∧
      (outcome mode limit).phase = .test ∧ (outcome mode limit).state.i.value = limit := by
  have endOf := complete mode limit limit .undef (clone {})
  have result := execution (decreases mode limit) {}
  have count : ((outer mode limit).run {}).tests = limit+1 := endOf.1
  rw [count] at result
  exact ⟨result,endOf.2.1,endOf.2.2.trans (Nat.zero_add _)⟩

end JsProof.Test262.ClassicForContinue
