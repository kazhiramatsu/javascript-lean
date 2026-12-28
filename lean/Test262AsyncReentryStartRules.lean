import Test262AsyncReentry
import Test262PromiseSpecTheorems
import Test262AsyncEdgeComplete

/-!
The constructor cases describe the entire initial queue. In both
nested programs request one is already pending when the first yield
suspends. Only the return program installs an inner catch reaction.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncReentry
open Async (Outcome unitResult)

open AsyncGeneratorQueue (Response Continuation Step Cursor beginRequest resume)
open AsyncGeneratorRequests (Buffer ended)
open Values (Datum)

def stopped (r : Response) (heap : GeneratorMeta.Store := {extra := ()}) : Actor :=
  {phase := .completed,queue := {issued := [0],delivered := [(0,r)]},heap}

def paused : Actor := {phase := .draining,queue := {issued := [0],pending := [0]}}

def running (ready : Bool) : Actor :=
  {queue := {issued := [0,1],pending := [0,1]},ready}

inductive Initial : Program → Actor → List Op → Prop
  | nextBare : Initial (.one .next false) {stopped ended with checks := [true]}
      [.alloc,.settle 0 (.fulfilled (.object 2))]
  | nextRead : Initial (.one .next true) (stopped ended)
      [.alloc,.settle 0 (.fulfilled (.object 2)),.alloc,.on 0 (.inspect 1),.alloc,.on 1 (.report 2)]
  | returnBare : Initial (.one .ret false) {paused with checks := [true]}
      [.alloc,.alloc,.settle 1 unitResult,.on 1 (.awaitValue 0 .finish)]
  | returnRead : Initial (.one .ret true) paused
      [.alloc,.alloc,.settle 1 unitResult,.on 1 (.awaitValue 0 .finish),
       .alloc,.on 0 (.inspect 2),.alloc,.on 2 (.report 3)]
  | throwRead {m} : Initial (.message m)
      {stopped (.reject (.object 1)) (errorHeap m) with checks := [true]}
      [.alloc,.settle 0 (.rejected (.object 1)),.alloc,.on 0 (.inspect 1),.alloc,.on 1 (.report 2)]
  | returnInside {v arg check tail first last} :
      Initial (.nested v (.returning arg check) tail first last) (running true)
      [.alloc,.alloc,.alloc,.on 1 (.middle 2),.alloc,.on 2 (.rescue true 3),
       .alloc,.settle 4 (.fulfilled (.scalar v)),.on 4 (.awaitValue 0 (.yielding (.body .propagate))),
       .alloc,.on 0 (.first 5),.alloc,.on 5 (.rescue false 6)]
  | throwInside {v m tail first last} :
      Initial (.nested v (.throwing m) tail first last) (running false)
      [.alloc,.alloc,.alloc,.on 1 (.middle 2),
       .alloc,.settle 3 (.fulfilled (.scalar v)),.on 3 (.awaitValue 0 (.yielding (.body .propagate))),
       .alloc,.on 0 (.first 4),.alloc,.on 4 (.rescue false 5)]

theorem Initial.run {p a ops} (h : Initial p a ops) : start p = some (a,ops) := by
  cases h <;> rfl

theorem initial_exists (p : Program) : ∃ a ops, Initial p a ops := by
  cases p with
  | one method inspect =>
    cases method <;> cases inspect
    · exact ⟨_,_,.nextBare⟩
    · exact ⟨_,_,.nextRead⟩
    · exact ⟨_,_,.returnBare⟩
    · exact ⟨_,_,.returnRead⟩
  | message => exact ⟨_,_,.throwRead⟩
  | nested v i tail first last =>
    cases i with
    | returning => exact ⟨_,_,.returnInside⟩
    | throwing => exact ⟨_,_,.throwInside⟩

theorem initial_iff {p a ops} : start p = some (a,ops) ↔ Initial p a ops := by
  refine ⟨?_,Initial.run⟩
  intro h
  obtain ⟨b,x,k⟩ := initial_exists p
  cases Option.some.inj (k.run.symm.trans h)
  exact k

end JsProof.Test262.AsyncReentry
