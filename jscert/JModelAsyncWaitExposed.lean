import JModelAsyncWaitWake

/-!
The public results and promise objects are fresh. Their capability
indices identify the same ordered list that enters the waiter queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitExposed
open Test262 Test262.AsyncAtomicNotify
open Objects (Heap)
open Flow.Linear (Code machine)
variable {H : Type} {h t : Heap H} {p : Prototypes} {j n : Nat}
  {x : AsyncAtomicNotify.Exposed} {xs : List AsyncAtomicNotify.Exposed}

def fresh (p : Prototypes) (j : Nat) : Code (Heap H) AsyncAtomicNotify.Exposed :=
  .read fun h =>
    let (id,u) := h.allocate (shell p)
    .write u (.read fun v =>
      let (slot,w) := v.allocate (filled p id)
      .write w (.done ⟨j,id,slot⟩))

theorem fresh_iff : Flow.Runs machine (fresh p j) h x t ↔ allocate p j h = (x,t) := by
  rw [Flow.Linear.runs_iff]
  exact ⟨Option.some.inj,congrArg some⟩

def build (p : Prototypes) (j : Nat) : Nat → Code (Heap H) (List AsyncAtomicNotify.Exposed)
  | 0 => .done []
  | n+1 => (fresh p j).bind fun head =>
      (build p (j+2) n).bind fun tail => .done (head :: tail)

theorem build_iff : Flow.Runs machine (build p j n) h xs t ↔ issue p j h n = (xs,t) := by
  induction n generalizing j h xs with
  | zero => rw [build,Flow.Runs.done_iff,issue,Prod.mk.injEq]
  | succ n ih =>
    rw [build,Flow.Runs.bind_iff,issue]
    constructor
    · rintro ⟨head,u,start,more⟩
      obtain ⟨tail,w,rest,last⟩ := Flow.Runs.bind_iff.mp more
      obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp last
      rw [fresh_iff.mp start]
      exact congrArg (fun pair => (head::pair.1,pair.2)) (ih.mp rest)
    · intro eq
      cases eq
      exact ⟨_,_,fresh_iff.mpr rfl,Flow.Runs.bind_iff.mpr ⟨_,_,ih.mpr rfl,.done⟩⟩

theorem installed (ran : Flow.Runs machine (build p j n) h xs t) : Issued p j n h xs t := by
  have data := issued p j n h
  rw [build_iff.mp ran] at data
  exact data

theorem addresses {S : Type} {caller key : Nat} {s u : WaitState S}
    (made : Flow.Runs machine (build p j n) h xs t)
    (enrolled : Flow.Runs machine (AsyncWaitWake.enroll caller key j n) s () u) :
    u.waiting key = s.waiting key ++ xs.map (Exposed.waiter caller) := by
  cases AsyncWaitWake.enrolled.mp enrolled
  rw [(installed made).waiters]
  exact (arrived caller key j n s).1

end JsProof.JSCert.Registered.AsyncWaitExposed
