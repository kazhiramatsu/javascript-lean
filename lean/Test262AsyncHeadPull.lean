import Test262AsyncHeadFinish

/-! The two transitions of each pull preserve the frame needed for
the following pull. The first task is registered before .then allocates
the two remaining client capabilities. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncHead
open AsyncEdge (allowed delivered pop send)
open Async (unitResult)

def startTable (v : Option Nat) : Tasks :=
  { fresh := 5, queue := [(.unwrap 1 v,itemResult v)],
    table := [(3,.pending [.notify]),(4,.pending []),(0,.pending [.inspect]),
      (3,.pending []),(1,.pending [.resume 1 v]),(2,.settled (itemResult v)),
      (2,.pending []),(1,.pending []),(0,.pending [])] }

def waiting (s : Tasks) (id : Nat) (past todo : List Nat) : World :=
  ⟨⟨.wrapping id,todo,past,past.getLast?⟩,s⟩

def resumeQueue (s : Tasks) (id : Nat) (v : Option Nat) :=
  (clear s).notify id [.resume id v] (ready id)

def taking (s : Tasks) (id : Nat) (past todo : List Nat) : World :=
  ⟨⟨.resuming id,todo,past,past.getLast?⟩,resumeQueue s id todo.head?⟩

def nextWaiting (s : Tasks) (id : Nat) (past : List Nat) (a : Nat) (xs : List Nat) : World :=
  let t := clear (resumeQueue s id (some a))
  waiting (arm t xs.head?) t.fresh (past ++ [a]) xs

theorem initial_armed (v : Option Nat) : Armed (startTable v) 1 v :=
  ⟨⟨(by decide : 4 < 5),rfl,rfl,rfl,rfl⟩,by decide,by decide,by decide,rfl,rfl⟩

theorem launched (p : Program) :
    p.driver.launch = some (waiting (startTable p.values.head?) 1 [] p.values) := by
  change send {} (some (Cursor.mk (.wrapping 1) p.values [] none,
    [AsyncEdge.Op.alloc] ++ pull 1 p.values.head? ++
      [AsyncEdge.Op.alloc,.on 0 .inspect,.alloc,.on 3 .notify])) = _
  cases p.values.head? <;> rfl

variable {s : Tasks} {id : Nat}

theorem unwrap_job (p : Program) (past todo : List Nat) (h : Armed s id todo.head?) :
    p.driver.engine.handle (pop (waiting s id past todo)) (.unwrap id todo.head?,itemResult todo.head?) =
      some (taking s id past todo) := by
  let q := (waiting s id past todo).data
  have guard : q.phase = .wrapping id ∧ todo.head? = q.todo.head? ∧
      itemResult todo.head? = .fulfilled (AsyncEdge.value todo.head?) := ⟨rfl,rfl,rfl⟩
  have popped : (pop (waiting s id past todo)).tasks = clear s := by
    change {s with queue := s.queue.tail} = _
    rw [h.queue]
    rfl
  change send (pop (waiting s id past todo)).tasks (unwrap q id todo.head? (itemResult todo.head?)) = _
  rw [popped,unwrap,allowed guard]
  exact delivered (s := clear s) (id := id) (ks := [.resume id todo.head?]) (r := ready id)
    (taking s id past todo).data h.adapter rfl

theorem advance_job (p : Program) (past : List Nat) (a : Nat) (xs : List Nat) :
    p.driver.engine.handle (pop (taking s id past (a :: xs))) (.resume id (some a),ready id) =
      some (nextWaiting s id past a xs) := by
  let t := clear (resumeQueue s id (some a))
  let q := (taking s id past (a :: xs)).data
  have guard : q.phase = .resuming id ∧ some a = q.todo.head? ∧ ready id = ready id :=
    ⟨rfl,rfl,rfl⟩
  change send t (resume t.fresh q id (some a) (ready id)) = _
  rw [resume,allowed guard]
  change (AsyncEdge.issue t (pull t.fresh xs.head?) >>= fun tasks =>
    some (AsyncEdge.World.mk (Cursor.mk (.wrapping t.fresh) xs (past ++ [a]) (some a)) tasks)) =
    some (waiting (arm t xs.head?) t.fresh (past ++ [a]) xs)
  rw [pull_armed,waiting,last_written]
  rfl

theorem end_job (p : Program) (h : Watching (resumeQueue s id none)) :
    p.driver.engine.handle (pop (taking s id p.values [])) (.resume id none,ready id) =
      some (checking p (resumeQueue s id none)) := by
  let t := clear (resumeQueue s id none)
  let q := (taking s id p.values []).data
  have guard : q.phase = .resuming id ∧ none = q.todo.head? ∧ ready id = ready id :=
    ⟨rfl,rfl,rfl⟩
  change send t (resume t.fresh q id none (ready id)) = _
  rw [resume,allowed guard]
  exact delivered (s := t) (id := 0) (ks := [.inspect]) (r := unitResult)
    (checked p) h.outer rfl

end JsProof.Test262.AsyncHead
