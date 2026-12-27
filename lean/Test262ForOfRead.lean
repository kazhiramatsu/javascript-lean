import Test262ForOfSyntax

/-!
Read a closed Script with a generator, an optional labelled loop,
function or throw assertion, and the exact postconditions. Sloppy
and strict code have the same observations in the admitted grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf
open AsyncFromSync (take)

/-- The flag may be declared either immediately before or immediately
after the counter, never twice. Only the labelled wrapper can use it. -/
def prologue (ts : Tokens) : Option (Wrapper × Tokens) := do
  let makeError := take [.word "var",.word "CustomError",.eq,.word "function",.lp,.rp,.lc,.rc,.semi]
  let before := makeError ts
  let ts ← produce "iterator" (before.getD ts)
  let flag := initializeVar "loop" (.word "true")
  let first := flag ts
  let ts ← initializeVar "i" (.number 0) (first.getD ts)
  let second := flag ts
  guard (!(first.isSome && second.isSome))
  let hasFlag := first.isSome || second.isSome
  let ts := second.getD ts
  if before.isSome then
    guard (!hasFlag)
    let ts ← take [.word "var",.word "error",.eq,.word "new",.word "CustomError",.lp,.rp,.semi] ts
    let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "CustomError",.comma,
      .word "function",.lp,.rp,.lc] ts
    pure (.expectThrow,ts)
  else
    match take [.word "outer",.colon,.word "while",.lp] ts with
    | some more =>
      let ts ← if hasFlag then
        take [.word "loop",.rp,.lc,.word "loop",.eq,.word "false",.semi] more
      else take [.word "true",.rp,.lc] more
      pure (.labelled hasFlag,ts)
    | none =>
      guard (!hasFlag)
      match take [.word "var",.word "result",.eq,.lp,.word "function",.lp,.rp,.lc] ts with
      | none => pure (.script,ts)
      | some more => pure (.invoke,more)

def epilogue (wrapper : Wrapper) (ts : Tokens) : Option (Scope × Tokens) := do
  match wrapper with
  | .script => pure (.direct,ts)
  | .labelled flag =>
    let (e,ts) ← poison ts
    pure (.labelled flag e,← take [.rc] ts)
  | .invoke =>
    let (e,ts) ← poison ts
    let ts ← take [.rc,.rp,.lp,.rp,.semi] ts
    let (n,ts) ← assertion "result" ts
    pure (.invoke e n,ts)
  | .expectThrow =>
    let (e,ts) ← poison ts
    pure (.expectThrow e,← take [.rc,.rp,.semi] ts)

def readLoop (ts : Tokens) : Option Loop := do
  let (code,ts) ← values ts
  let (wrapper,ts) ← prologue ts
  let ts ← head "x" "iterator" ts
  let (r,ts) ← region wrapper ts
  let (scope,ts) ← epilogue wrapper ts
  let (n,[]) ← assertion "i" ts | none
  pure ⟨code,scope,r,n⟩

def abrupt : Profile Loop LoopResult := ⟨readLoop,Loop.eval,Loop.valid⟩


theorem terminal {g t : Cursor} {result}
    (pull : g.pull = (result,t)) (over : ∀ x, result ≠ .item x) :
    t.stage = .completed := by
  rw [Cursor.pull] at pull
  split at pull
  · rename_i done
    cases pull
    exact done
  · cases h : g.code.values with
    | nil =>
      rw [h] at pull
      cases hp : g.code.poison <;> rw [hp] at pull <;> cases pull <;> rfl
    | cons x xs =>
      rw [h] at pull
      cases pull
      exact False.elim (over x rfl)

theorem completed {S : Type} {body : Body S} {n v s r}
    (run : Execution (generator body) [] n v s r) :
    r.state.generator.stage = .completed ∧
    r.state.generator.pull = (.done,r.state.generator) := by
  have done : r.state.generator.stage = .completed := by
    obtain ⟨_,_,z,_,_,last⟩ := run.effects
    cases h : r.why with
    | closed pending => exact (generator_closed run h).2.1
    | exhausted =>
      rw [Last,h] at last
      have g : z.generator.pull = (.done,r.state.generator) :=
        congrArg (fun p => (p.1,p.2.generator)) last.1
      exact terminal g (fun _ impossible => by cases impossible)
    | protocol err =>
      rw [Last,h] at last
      have g : z.generator.pull = (.failed err,r.state.generator) :=
        congrArg (fun p => (p.1,p.2.generator)) last.1
      exact terminal g (fun _ impossible => by cases impossible)
  exact ⟨done,by rw [Cursor.pull,done,ite_eq_left rfl]⟩

theorem checked {strict source} (ok : Pass abrupt strict source) :
    ∃ ts p r n, LexedWith lexAll strict source ts ∧ readLoop ts = some p ∧
      n ≤ p.code.values.length + 1 ∧
      Execution (generator p.region.body) [] n .undef ⟨.start p.code,{}⟩ r ∧
      p.scope.satisfied r.exit = true ∧
      (Completions.Scalar.num r.state.localState.i).datum =
        (Completions.Scalar.num p.expected).datum ∧
      r.state.generator.pull = (.done,r.state.generator) ∧
      (∀ pending, r.why = .closed pending → r.exit = pending ∧
        r.state.generator.stage = .completed ∧
        r.state.generator.pull = (.done,r.state.generator)) := by
  obtain ⟨ts,p,r,lexed,read,run,ok⟩ := ok
  obtain ⟨n,le,steps⟩ := Loop.execution (p := p) run
  obtain ⟨wrapper,count⟩ := Loop.observations (p := p) ok
  exact ⟨ts,p,r,n,lexed,read,le,steps,wrapper,count,(completed steps).2,
    fun _ pending => Loop.observed_close (p := p) run pending⟩

end JsProof.Test262.ForOf
