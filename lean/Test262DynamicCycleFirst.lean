import Test262DynamicCycleRelease

/-!
First dynamic request. A and C finish before B throws. The recorded rejection reaches the entry and X, encountering the entry a second time through X. A and C retain empty error slots. B has a stored error but no top-level capability. The proof is parametric in the identity of the thrown Error.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCycle
open ModuleDynamic (returned)

-- Name consecutive states explicitly so the kernel checks each
-- transition locally. All records include the full promise table.
def initial : State :=
  {cells := discovered,nextIndex := 5,nextOrder := 5,started := [.a],
   tasks := {
     fresh := 4,queue := [(.resume .a 2,zero)],
     table := [(1,.pending [.publish 0]),(3,.settled zero),(3,.pending []),
       (2,.pending [.complete .a]),(2,.pending []),(1,.pending []),
       (0,.pending [.caught .entry]),(0,.pending [])]}}

def settled (s : State) (address : Nat) (job : Job) (r : Async.Outcome) : State :=
  {s with tasks := {s.tasks with
    table := (address,.settled r) :: s.tasks.table,
    queue := [(job,r)]}}

def sleeping (s : State) (address : Nat) (v : Vertex) : Tasks :=
  {fresh := address+2,queue := [(.resume v address,zero)],
   table := [(address+1,.settled zero),(address+1,.pending []),
     (address,.pending [.complete v]),(address,.pending [])] ++ s.tasks.table}

def done (c : Cell) (error : Option Nat := none) : Cell :=
  {c with status := .done,order := none,failure := error}

def aResumed (_ : Nat) := settled initial 2 (.complete .a) returned

def cStarted (id : Nat) : State :=
  {initial with
    cells := {discovered with a := done discovered.a,c := {discovered.c with pending := 0}},
    started := [.a,.c],completed := [.a],tasks := sleeping (aResumed id) 4 .c}

def cResumed (id : Nat) := settled (cStarted id) 4 (.complete .c) returned

def bStarted (id : Nat) : State :=
  {initial with
    cells := {discovered with
      a := done discovered.a,c := done {discovered.c with pending := 0},
      b := {discovered.b with pending := 0}},
    started := [.a,.c,.b],completed := [.a,.c],tasks := sleeping (cResumed id) 6 .b}

def bResumed (id : Nat) := settled (bStarted id) 6 (.complete .b) (rejected id)

def escaped (id : Nat) : State :=
  let s := settled (bResumed id) 1 (.publish 0) (rejected id)
  {s with cells := {s.cells with
    entry := done s.cells.entry (some id),b := done s.cells.b (some id),
    x := done s.cells.x (some id)},rejected := [.b,.entry,.x],skipped := [.entry]}

def published (id : Nat) := settled (escaped id) 0 (.caught .entry) (rejected id)

def caught (id : Nat) : State :=
  let s := published id
  {s with tasks := {s.tasks with queue := []}}

structure Trace (id : Nat) : Prop where
  visit : first = some initial
  start : Traversed initial
  resumeA : step plan id initial = some (aResumed id)
  signalA : (aResumed id).tasks.queue = [(.complete .a,returned)]
  finishA : step plan id (aResumed id) = some (cStarted id)
  startC : (cStarted id).tasks.queue = [(.resume .c 4,zero)]
  resumeC : step plan id (cStarted id) = some (cResumed id)
  signalC : (cResumed id).tasks.queue = [(.complete .c,returned)]
  finishC : step plan id (cResumed id) = some (bStarted id)
  startB : (bStarted id).tasks.queue = [(.resume .b 6,zero)]
  resumeB : step plan id (bStarted id) = some (bResumed id)
  signalB : (bResumed id).tasks.queue = [(.complete .b,rejected id)]
  rejectB : step plan id (bResumed id) = some (escaped id)
  relay : (escaped id).tasks.queue = [(.publish 0,rejected id)]
  forward : step plan id (escaped id) = some (published id)
  deliver : (published id).tasks.queue = [(.caught .entry,rejected id)]
  read : consume .entry (published id) = some (caught id,.object id)

theorem trace (id : Nat) : Trace id :=
  ⟨rfl,⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl⟩

structure Stopped (id : Nat) (s : State) : Prop where
  started : s.started = [.a,.c,.b]
  fulfilled : s.completed = [.a,.c]
  failure : s.rejected = [.b,.entry,.x]
  deduplicated : s.skipped = [.entry]
  finalState : ∀ v, (s.cell v).status = .done
  roots : ∀ v, (s.cell v).root = (discovered.get v).root
  successA : (s.cell .a).failure = none
  successC : (s.cell .c).failure = none
  rejectedB : (s.cell .b).failure = some id
  rejectedX : (s.cell .x).failure = some id
  rejectedEntry : (s.cell .entry).failure = some id
  top : (s.cell .entry).capability = some 1
  empty : (s.cell .b).capability = none
  first : s.tasks.lookup 0 = some (.settled (rejected id))
  propagated : s.tasks.lookup 1 = some (.settled (rejected id))
  available : s.tasks.fresh = 8
  quiet : s.tasks.unhandled = [] ∧ s.tasks.queue = []

theorem stopped (id : Nat) : Stopped id (caught id) :=
  ⟨rfl,rfl,rfl,rfl,by intro v;cases v <;> rfl,by intro v;cases v <;> rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Stopped.separated {id s} (h : Stopped id s) :
    (s.cell .c).failure ≠ (s.cell .b).failure ∧ (s.cell .c).root = some .b ∧
    (s.cell .a).root = some .b := by
  refine ⟨?_,h.roots _,h.roots _⟩
  rw [h.successC,h.rejectedB]; intro eq; cases eq

end JsProof.Test262.DynamicCycle
