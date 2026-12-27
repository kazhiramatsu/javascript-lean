import Test262AsyncOptionalAwaitMachine

/-!
A single resume job is present at each boundary. Registering
the next Await on a freshly allocated and already fulfilled promise
queues a new job without touching either of the two pending promises.
The terminal step, including the empty loop, uses the same invariant.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OptionalAwait
open GeneratorMeta (key num flag Store)
open AsyncEdge (Driver Op Total Drains Transition World)

structure Ready (s : State) (j : Async.Job Tag) : Prop where
  work : s.queue = [j]
  caught : s.unhandled = []
  base : s.lookup 0 = some (.pending [.report])
  result : s.lookup 2 = some (.pending [])
  high : 2 < s.fresh

def init (p : Program) : State :=
  {fresh := 3,queue := [waiting p 0],
   table := [(0,.pending [.report]),(2,.pending []),(1,.settled (token 0)),
     (1,.pending []),(0,.pending [])]}

theorem launched (p : Program) :
    (driver p).launch = some (World.mk (pending p 0) (init p)) := by
  change AsyncEdge.send {} (beginLoop p) = _
  rw [beginLoop,entered]
  dsimp only [Bind.bind,Option.bind]
  rw [show request p 1 {heap := space 0} =
    some (pending p 0,block 1 0 (atPull p 0).1) from requested (Nat.zero_le p.limit) 1]
  rfl

theorem prepared (p : Program) : Ready (init p) (waiting p 0) :=
  ⟨rfl,rfl,rfl,rfl,(by decide : 2 < 3)⟩

def pushed (s : State) (i : Nat) (r : Reply) : State :=
  let t := s.alloc.notify s.fresh [] (token i)
  {t with queue := t.queue ++ [(.resume r,token i)],unhandled := t.unhandled.erase s.fresh}

theorem raised (s : State) (i : Nat) (r : Reply) :
    AsyncEdge.issue s (block s.fresh i r) = some (pushed s i r) := by
  change AsyncEdge.issue s.alloc [.settle s.fresh (token i),.on s.fresh (.resume r)] = _
  rw [AsyncEdge.issue,AsyncEdge.Op.apply,Async.State.settle_pending s.allocated _ rfl]
  let t := s.alloc.notify s.fresh [] (token i)
  have done : t.lookup s.fresh = some (.settled (token i)) := s.alloc.put_here _ _
  change AsyncEdge.issue t [.on s.fresh (.resume r)] = _
  rw [AsyncEdge.issue,AsyncEdge.Op.apply,Async.State.subscribe_settled done]
  rfl

theorem pushed_lookup {s : State} {id i : Nat} {r : Reply} (lt : id < s.fresh) :
    (pushed s i r).lookup id = s.lookup id :=
  (s.alloc.notify_preserves s.fresh id [] (token i) (Nat.ne_of_gt lt)).trans
    (s.alloc_preserves id lt)

def popped (s : State) : State := {s with queue := s.queue.tail}

theorem Ready.pushed {s : State} {j : Async.Job Tag} (ready : Ready s j) (i : Nat) (r : Reply) :
    Ready (OptionalAwait.pushed (popped s) i r) (.resume r,token i) := by
  constructor
  · change s.queue.tail ++ [] ++ [(.resume r,token i)] = _
    rw [ready.work]; rfl
  · change s.unhandled.erase s.fresh = _
    rw [ready.caught]; rfl
  · exact (pushed_lookup (s := popped s) (r := r) (i := i) (Nat.lt_trans (by decide : 0 < 2) ready.high)).trans ready.base
  · exact (pushed_lookup (s := popped s) (r := r) (i := i) ready.high).trans ready.result
  · exact Nat.lt_succ_of_lt ready.high

theorem resumed {p : Program} {i : Nat} (lt : i < p.limit) (s : State) :
    (driver p).engine.handle (AsyncEdge.pop ⟨pending p i,s⟩) (waiting p i) =
      some (World.mk (pending p (i+1)) (pushed (popped s) (i+1) (atPull p (i+1)).1)) := by
  change AsyncEdge.send (popped s) (react p (popped s).fresh (pending p i) (waiting p i)) = _
  rw [progressed lt]
  change (AsyncEdge.issue (popped s) (block (popped s).fresh (i+1) (atPull p (i+1)).1) >>= _) = _
  rw [raised]
  rfl

end JsProof.Test262.OptionalAwait
