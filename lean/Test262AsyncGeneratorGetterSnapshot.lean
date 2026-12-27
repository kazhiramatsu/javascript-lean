import Test262AsyncGeneratorGetterEffects

/-!
Assertions execute in order until a mismatch. The host summary is proved by induction over arbitrary test lists. Intermediate snapshots have no trust role. Each Path step requires the actual front job and successful execution of that handler.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open PromiseMethod (World Job)

def note (w : World) (ts : List Test) : World :=
  let checks := w.host.checks && passes ts
  let trace := w.host.trace ++ (observed ts).map (fun t => Async.Event.check t.ok)
  {w with host := {w.host with checks,trace}}

theorem note_nil (w : World) : note w [] = w := by
  unfold note
  rw [passes,observed,List.map_nil,List.append_nil,Bool.and_true]

theorem note_head (w : World) (t : Test) (ts : List Test) (ok : t.ok = true) :
    note w (t :: ts) = note (w.check true) ts := by
  unfold note
  rw [passes,observed,ite_eq_left ok,List.map_cons,ok,Bool.true_and]
  unfold World.check Async.Runtime.push
  dsimp only
  rw [List.append_assoc,Bool.and_true]
  rfl

theorem note_stop (w : World) (t : Test) (ts : List Test) (bad : t.ok = false) :
    note w (t :: ts) = w.check false := by
  unfold note
  rw [passes,observed,bad]
  change {w with host := {w.host with checks := w.host.checks && (false && passes ts), trace := w.host.trace ++ [Async.Event.check t.ok]}} = _
  rw [bad]
  rfl

theorem asserted (w : World) (ts : List Test) (ops : Ops) :
    execute w (assertions ts ++ ops) = execute (note w ts) ops := by
  induction ts generalizing w with
  | nil => rw [note_nil]; rfl
  | cons t ts ih =>
    cases ok : t.ok with
    | false =>
      rw [note_stop w t ts ok,assertions,observed,ok]
      change execute w (.check t.ok :: ops) = _
      rw [ok]; rfl
    | true =>
      rw [note_head w t ts ok,assertions,observed,ok]
      change execute w (.check t.ok :: (assertions ts ++ ops)) = _
      rw [ok]
      exact ih _

def stateOf (v : Option State) : State :=
  v.getD ⟨{},{heap := initial}⟩

theorem checkedState {v : Option State} (ok : v.isSome = true) :
    v = some (stateOf v) := by
  cases v with
  | none => cases ok
  | some => rfl

def Program.first (p : Program) : State := stateOf p.launch

theorem Program.started (p : Program) : p.launch = some p.first := by
  apply checkedState
  obtain ⟨_,position,_⟩ := p
  cases position <;> rfl

def reaction (id : Nat) (r : Async.Outcome) : Job := (.reaction (pair id) marker,r)
def doneJob (id : Nat) (r : Async.Outcome) : Job := (.reaction (pair id) terminal,r)
def nextResult (id : Nat) := Async.Outcome.fulfilled (object id)
def leap (p : Program) (s : State) (j : Job) : State := stateOf (handle p (pop s) j)

inductive Path (p : Program) : State → List Job → State → Prop where
  | empty : Path p s [] s
  | step {s v : State} {j js t} : (∃ rest, s.world.tasks.queue = j :: rest) →
      handle p (pop s) j = some v →
      Path p v js t → Path p s (j :: js) t

theorem Path.join {p : Program} {s t u : State} {js ks : List Job}
    (path : Path p s js t) (rest : Reactions.Runs p.engine t ks u) :
    Reactions.Runs p.engine s (js ++ ks) u := by
  induction path with
  | empty => exact rest
  | step head ok _ ih =>
    obtain ⟨_,q⟩ := head
    exact .next q ok (ih rest)

end JsProof.Test262.AsyncGeneratorGetter
