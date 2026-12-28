import Test262JumpBlockBody

/-!
An independently specified state and access history are checked against execution. Matching the guard alone would miss a skipped initializer or a wrong break target.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpBlock
open JumpGroup (Atom)

/-- Observable state just before the final guard, including counter events.
Any early return omits the second do. Only a break to the inner label
reaches the outer declaration. -/
def projected (mode : Bool) (p : Form) : Store :=
  let s := initial p.home mode p.nested
  match p with
  | .global n _ => {s.set .x n with another := true}
  | .called atX child =>
    let next := ((s.inspect .x).set .x 1).inspect .x
    if 1 = atX then {next with returned := true}
    else match child with
      | none => {next with another := true}
      | some sub =>
        let inside := ((next.inspect .xx).set .xx 1).inspect .xx
        if 1 = sub.returnsAt then {inside with returned := true}
        else if sub.localBreak then
          let copied := if mode then Alias.installed else .absent
          {(inside.inspect .y).set .y 1 with
            another := true,scope := ⟨.procedure,copied,none,true⟩}
        else {inside with another := true}

def Finished (mode : Bool) (p : Form) :=
  execute mode p = some (.normal (some .undef),projected mode p)

def complete (mode : Bool) (p : Form) :=
  match execute mode p with
  | some (.normal (some .undef),s) => decide (s = projected mode p)
  | _ => false

theorem complete_iff {mode p} : complete mode p = true ↔ Finished mode p := by
  unfold complete Finished
  constructor
  · intro ok
    split at ok
    · next e =>
      rw [of_decide_eq_true ok] at e
      exact e
    · cases ok
  · intro e
    rw [e]
    exact decide_eq_true rfl

theorem abrupt_global (mode : Bool) (n skip : Nat) (safe : n ≤ 2^53) :
    Finished mode (.global n skip) := by
  let s := initial .script mode false
  let t := s.set .x n
  have written : set .x n false {s with scope := s.scope.enter} =
      some (.normal (some (.number n)),{t with scope := s.scope.enter}) := by
    unfold set
    dsimp only [guard]
    rw [ite_eq_left safe]
    rfl
  have early : prelude (.global n skip) {s with scope := s.scope.enter} =
      some (.stop none (some (.number n)),{t with scope := s.scope.enter}) := by
    dsimp only [prelude,label,TryFlow.withLabel]
    rw [follow,TryFlow.withLabel,written];rfl
  have closed : primary (.global n skip) s =
      some (.normal (some (.number n)),t) :=
    bare outerName (dead_declaration early rfl)
  exact after_break closed

theorem scoped_result (mode : Bool) (p : Form) :
    (projected mode p).scope.lexical = none ∧
      (projected mode p).scope.home = p.home ∧
      (projected mode p).another = !(projected mode p).returned := by
  cases p with
  | global => exact ⟨rfl,rfl,rfl⟩
  | called atX child =>
    cases child with
    | none =>
      dsimp only [projected]
      split <;> exact ⟨rfl,rfl,rfl⟩
    | some sub =>
      dsimp only [projected]
      split
      · exact ⟨rfl,rfl,rfl⟩
      · split
        · exact ⟨rfl,rfl,rfl⟩
        · split <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.JumpBlock
