import Test262AsyncElementsRegular
import Test262AsyncElementsExtra

/-!
The two trusted lexers have complementary punctuation. Receiver, class
elements, the destructive helper including its restore option, and both
callbacks are checked on every route. This profile is for positive async
Scripts with exactly propertyHelper.js included.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncElements

inductive Input where
  | regular (ts : Classes.Tokens)
  | extended (ts : Classes.PrivateGenerator.Tokens)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive File where
  | regular (p : Program)
  | extended (p : Rich)
  deriving Repr, DecidableEq, Lean.ToExpr

-- The public-field callback contains additional helper calls. Passing
-- their full source to the rich reader retains computed-key information.
def lexAll (body : String) : Result Input := do
  if let .ok ts := Classes.lexAll body then
    if ts.countP (fun t => t.kind == .word "verifyProperty") == 1 then return .regular ts
  return .extended (← Classes.PrivateGenerator.lexAll body)

def read : Input → Option File
  | .regular ts => (parse ts).map .regular
  | .extended ts => (rich ts).map .extended

def File.method : File → Entry
  | .regular p => p.method
  | .extended p => p.method

def File.run : File → Option Classes.Store
  | .regular p => p.run (Classes.applyCode 12)
  | .extended p => p.run (Classes.applyCode 12)

def File.Success (p : File) (last : Classes.Store) : Prop :=
  match p with
  | .regular q => q.Success (Classes.applyCode 12) last
  | .extended q => q.Success (Classes.applyCode 12) last

theorem File.run_iff (p : File) (last : Classes.Store) :
    p.run = some last ↔ p.Success last := by
  cases p with
  | regular q => exact Program.run_iff q _ _
  | extended q => exact Rich.run_iff q _ _

def File.check (p : File) : Bool := p.run.isSome

theorem File.check_iff (p : File) : p.check = true ↔ ∃ last, p.Success last := by
  unfold check
  constructor
  · intro ok
    cases run : p.run with
    | none => rw [run] at ok; cases ok
    | some last => exact ⟨last,(run_iff _ _).mp run⟩
  · rintro ⟨last,done⟩
    rw [(run_iff _ _).mpr done]
    rfl

theorem File.Success.unique {p : File} {last other : Classes.Store}
    (a : p.Success last) (b : p.Success other) : last = other :=
  Option.some.inj (((run_iff _ _).mpr a).symm.trans ((run_iff _ _).mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p last, LexedWith lexAll strict effective ts ∧ read ts = some p ∧ p.Success last

theorem pass {src header body : String} {ts : Input} {p : File}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : read ts = some p) (ok : p.check = true)
    (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨last,works⟩ := p.check_iff.mp ok
  exact ⟨ts,p,last,lexedWith lexAll bind comment tokens strict,parsed,works⟩

theorem Pass.checked {strict : Bool} {effective : String} (proved : Pass strict effective) :
    ∃ ts p, LexedWith lexAll strict effective ts ∧ read ts = some p ∧ p.check = true := by
  obtain ⟨ts,p,last,lex,parsed,done⟩ := proved
  exact ⟨ts,p,lex,parsed,p.check_iff.mpr ⟨last,done⟩⟩

def File.expected : File → Values.Datum
  | .regular p => p.expected
  | .extended p => p.expected

def Receipt (e : Entry) (expected : Values.Datum) (last : Classes.Store) : Prop :=
  ∃ made seen restored r assertions start finish,
    Classes.WithProperties.Completes (Classes.applyCode 12) made e.setup.tail seen ∧
    e.Recovered seen restored ∧ e.Entered (Classes.applyCode 12) restored r ∧
    r.value = expected ∧
    launch e.generator r.value r.now r.whenReady = some start ∧
    Runs (inspect expected assertions) start (schedule e.generator) finish ∧
    finish.reported = true ∧ finish.ledger.queue = [] ∧ finish.ledger.unhandled = [] ∧
    (List.range finish.ledger.fresh).all (settled finish.ledger) = true ∧
    finish.heap = last ∧ assertions r.whenReady = some last

theorem Entry.Trace.receipt {e : Entry} {expected : Values.Datum} {made last : Classes.Store}
    {assertions : Assertions} (ok : e.Trace (Classes.applyCode 12) made expected assertions last) :
    Receipt e expected last := by
  obtain ⟨seen,restored,r,first,probe,call,same,delivery,after⟩ := ok.effects
  obtain ⟨start,finish,init,run,done,empty,clean,all,heap⟩ := delivery.quiescent
  exact ⟨made,seen,restored,r,assertions,start,finish,first,probe,call,same,init,run,
    done,empty,clean,all,heap,after⟩

theorem File.Success.receipt {p : File} {last : Classes.Store} (ok : p.Success last) :
    Receipt p.method p.expected last := by
  cases p with
  | regular q =>
    obtain ⟨_,_,_,_,trace⟩ := ok
    exact trace.receipt
  | extended q =>
    change q.Success _ last at ok
    unfold Rich.Success at ok
    cases body : q.body <;> rw [body] at ok
    · obtain ⟨_,_,_,trace⟩ := ok
      exact trace.receipt
    · obtain ⟨_,_,trace⟩ := ok
      exact trace.receipt

theorem schedule_counts (gen : Bool) :
    (schedule gen).count .inspect = 1 ∧ (schedule gen).count .report = 1 ∧
    (schedule gen).length = (if gen then 5 else 4) := by
  cases gen <;> exact ⟨rfl,rfl,rfl⟩

theorem Pass.completed {strict : Bool} {effective : String} (ok : Pass strict effective) :
    ∃ ts p last, LexedWith lexAll strict effective ts ∧ read ts = some p ∧
      p.Success last ∧ Receipt p.method p.expected last := by
  obtain ⟨ts,p,last,lex,parsed,done⟩ := ok
  exact ⟨ts,p,last,lex,parsed,done,done.receipt⟩

end JsProof.Test262.AsyncElements
