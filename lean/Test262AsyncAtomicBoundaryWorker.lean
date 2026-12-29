import Test262AsyncAtomicBoundaryMemory
import Test262AsyncAtomicFastWorker
import ObjectArrayJoinTrace

/-!
The worker has no broadcast input. Each waitAsync returns immediately, then the Await reaction resumes in its own job. Two direct reports precede an ordered loop and a single joined report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicBoundary
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicViews (Generator Shape span History Instruction Boundary Accessed memory)
open Objects.TypedArrays (Element Witness)
open TypedArrayResize (format)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicImmediate (Answer)

open AsyncAtomicAgent (Ledger)
open AsyncAtomicFast (Active Worker BeforeSend Sent Left messages suspensions newlyStarted)

def awaited (a : Answer) : Sent := ⟨true,⟨[],a⟩⟩

def results : List Generator → List Sent
  | [] => []
  | _::gs => awaited .mismatch :: results gs

def slots (gs : List Generator) :=
  awaited .timed :: awaited .mismatch :: results gs

def joined (xs : List Text) := Objects.ArrayJoin.render [44] 0 [] xs

def outputs (a b : Text) (xs : List Text) :=
  [ascii "A " ++ a,ascii "B " ++ b,ascii "C " ++ joined xs]

def reports (gs : List Generator) :=
  outputs Answer.timed.string Answer.mismatch.string (messages (results gs))

theorem truthy (mem : x ∈ reports gs) : (Datum.text x).truth = true := by
  cases mem with
  | head => rfl
  | tail _ mem =>
    cases mem with
    | head => rfl
    | tail _ mem =>
      cases mem with
      | head => rfl
      | tail _ mem => cases mem

theorem countdown (gs : List Generator) :
    suspensions (results gs) = gs.length ∧ (messages (results gs)).length = gs.length := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    constructor
    · change 1 + suspensions (results gs) = gs.length + 1
      rw [ih.1,Nat.add_comm]
    · exact congrArg Nat.succ ih.2

/-- The await steps expose intermediate strings inside the worker.
Only the first two are sent directly. Results of the loop accumulate
in a dense private array before a single join. -/
inductive Iteration (big little : Bool) :
    List Generator → Bytes → Ledger → List Text → Bytes → Ledger → Prop where
  | empty : Iteration big little [] h s [] h s
  | more :
      g.raw = some n →
      reaches big n g.index .store → reaches big n g.index .waitAsync →
      History (element big) little h ((loop big).iteration g) k →
      wait big (literal big 0) .omitted 37 = some a →
      BeforeSend s (awaited a) u →
      Iteration big little gs k u xs t v →
      Iteration big little (g::gs) h s (a.string::xs) t v

theorem iterations (run : Worker s (results gs) xs out)
    (big little : Bool) (h : Bytes) :
    ∃ k t, Iteration big little gs h s xs k t ∧
      History (element big) little h ((loop big).body gs) k ∧
      t.settle 0 AsyncAtomicAgent.unit = some out := by
  induction gs generalizing h s xs with
  | nil =>
    cases run with
    | done finish => exact ⟨h,s,.empty,.nil,finish⟩
  | cons g gs ih =>
    cases run with
    | send first rest =>
      obtain ⟨n,raw,_,store,index⟩ := two_indices big g
      obtain ⟨k,now⟩ := (checked big).iteration g little h
      obtain ⟨t,u,more,later,done⟩ := ih rest k
      exact ⟨_,u,.more raw store index now (immediate big).2.2 first more,
        now.append later,done⟩

structure Produced (big little : Bool) (gs : List Generator) (h : Bytes)
    (msgs : List Text) (k : Bytes) (out : Ledger) : Prop where
  bytes : History (element big) little h (code big gs) k
  steps : ∃ mid s t u a b xs,
    History (element big) little h (start big) mid ∧
    (span (element big) little 0).read mid = 0 ∧
    wait big (literal big 0) (.literal .zero) 0 = some a ∧
    BeforeSend newlyStarted (awaited a) s ∧
    wait big (literal big 37) (.literal .zero) 0 = some b ∧
    BeforeSend s (awaited b) t ∧
    Iteration big little gs mid t xs k u ∧
    msgs = outputs a.string b.string xs ∧
    u.settle 0 AsyncAtomicAgent.unit = some out
  left : Left out (1 + (1 + (1 + gs.length)))

theorem produce (big little : Bool) (gs : List Generator) (h : Bytes) :
    ∃ k out, Produced big little gs h (reports gs) k out := by
  obtain ⟨mid,seed,zero⟩ := setup big little h
  obtain ⟨out,worker,left⟩ :=
    AsyncAtomicFast.worker_total AsyncAtomicFast.started (slots gs)
  cases worker with
  | send first later =>
    cases later with
    | send second looped =>
      obtain ⟨k,u,iter,body,done⟩ := iterations looped big little mid
      refine ⟨k,out,seed.append body,
        ⟨mid,_,_,u,_,_,_,seed,zero,(immediate big).1,first,(immediate big).2.1,
          second,iter,rfl,done⟩,?_⟩
      rw [← (countdown gs).1]
      exact left

end JsProof.Test262.AsyncAtomicBoundary
