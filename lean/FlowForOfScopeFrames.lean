import FlowLexicalMemory
import FlowLinearQuery
import FlowClassEvents
import FlowSeries
import Test262ForOfScopeLoops

/-!
Fresh environments close over the next slot in a shared memory. A var
write updates the outer cell in place. Both histories split at any input
prefix and a closure reads from the caller's poststate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open ForOf.Lexical (Address Closure Memory Environment Answer Atom Body Slot globals temporary num)
variable {h t : Memory} {env : Environment} {imm : Bool} {xs ys : List Atom}
  {f : Closure} {fs : List Closure} {answer : Answer}


open ForOf.Lexical (collect)

def enter (parent : Environment) (immutable : Bool) (v : Atom) : Code Memory Environment :=
  .read fun s =>
    let env := s.fresh parent immutable
    .write (s.bind immutable v) (.done env)

def capture (parent : Environment) (immutable : Bool) (v : Atom) : Code Memory Closure :=
  (enter parent immutable v).bind fun e => .done ⟨e,.returning⟩

def frames (parent : Environment) (immutable : Bool) :=
  Flow.Events.compile (capture parent immutable)

theorem frames_eq (parent : Environment) (immutable : Bool) (xs : List Atom) (h : Memory) :
    effect (frames parent immutable xs) h = some (collect parent immutable h xs).swap := by
  induction xs generalizing h with
  | nil => rfl
  | cons v vs ih =>
    rw [frames,Flow.Events.compile,sequence,collect]
    dsimp only [Bind.bind,Option.bind,capture,enter,Flow.Plan.bind,effect]
    rw [sequence]
    rw [frames] at ih
    rw [ih];rfl

theorem frames_iff : Trace (frames env imm xs) h fs t ↔
    collect env imm h xs = (t,fs) := by
  rw [Trace,trace_iff,frames_eq,Option.some.injEq]
  cases collect env imm h xs
  constructor <;> intro eq <;> cases eq <;> rfl

theorem frames_append : Trace (frames env imm (xs ++ ys)) h fs t ↔
    ∃ first mid last, Trace (frames env imm xs) h first mid ∧
      Trace (frames env imm ys) mid last t ∧ fs = first ++ last :=
  Flow.Events.trace_append

theorem reads (ran : Trace (frames env imm xs) h fs t) :
    ForOf.Lexical.invokeList t fs = ForOf.Lexical.answers xs := by
  have eq := ForOf.Lexical.captured env imm h xs
  rw [frames_iff.mp ran] at eq
  exact eq

def write (v : Atom) : Code Memory Unit :=
  .read fun s => .write {s with outside := .initialized v} (.done ())

def writes := Flow.Series.compile write

theorem writes_eq (xs : List Atom) (h : Memory) :
    effect (writes xs) h = some ((),xs.foldl Memory.outerWrite h) := by
  induction xs generalizing h with
  | nil => rfl
  | cons v vs ih =>
    rw [writes,Flow.Series.compile,sequence]
    exact ih (h.outerWrite v)

theorem writes_append : Trace (writes (xs ++ ys)) h () t ↔
    ∃ u, Trace (writes xs) h () u ∧ Trace (writes ys) u () t :=
  Flow.Series.trace_append

def late (h : Memory) (x : Code Memory Answer) : Query.Op Answer :=
  (isolate h x).bind fun pair => .done pair.1

theorem late_invocation (h : Memory) (f : Closure) :
    Query.eval (late h (LexicalMemory.invoke f)) = f.invoke h := by
  rw [late,Query.bind,Query.run,LexicalMemory.invoke_eq]
  cases f.invoke h <;> rfl

theorem late_read (h : Memory) (env : Environment) :
    Query.eval (late h (LexicalMemory.load env)) = ForOf.Lexical.load h env := by
  rw [late,Query.bind,Query.run,LexicalMemory.load_eq]
  cases ForOf.Lexical.load h env <;> rfl

end JsProof.Test262.ForOfScopeComposition
