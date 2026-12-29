import Test262ModuleTraversalQueue

/-!
A successful closed graph run proves coverage of the whole supplied
graph. Every source is visited, started and completed exactly once.
The bound only limits search. A stopped traversal, an unsettled
execution capability or an outstanding dependency makes the check fail.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleTraversal
open ModuleAncestors (Names member member_iff)

def unique : Names → Bool
  | [] => true
  | k::ks => !member k ks && unique ks

theorem unique_iff {xs} : unique xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => exact iff_of_true rfl .nil
  | cons x xs ih =>
    rw [unique,Bool.and_eq_true,List.nodup_cons,ih]
    cases eq : member x xs with
    | true =>
      have yes := member_iff.mp eq
      simp only [yes,not_true_eq_false,Bool.not_true,Bool.false_eq_true]
    | false =>
      have no : x ∉ xs := fun h => by rw [member_iff.mpr h] at eq; contradiction
      exact ⟨fun ⟨_,tail⟩ => ⟨no,tail⟩, fun ⟨_,tail⟩ => ⟨rfl,tail⟩⟩

def cover (xs ys : Names) :=
  unique ys && xs.all (fun k => member k ys) && ys.all (fun k => member k xs)

structure Covers (xs ys : Names) : Prop where
  once : ys.Nodup
  iff : ∀ x, x ∈ xs ↔ x ∈ ys

theorem every {α : Type} {xs : List α} {test : α → Bool} (ok : xs.all test = true) :
    ∀ x ∈ xs, test x = true := by
  induction xs with
  | nil => intro x mem; cases mem
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro x mem
    cases mem with
    | head => exact ok.1
    | tail _ inRest => exact ih ok.2 _ inRest

theorem covered {xs ys} (ok : cover xs ys = true) : Covers xs ys := by
  simp only [cover,Bool.and_eq_true] at ok
  obtain ⟨⟨once,forward⟩,back⟩ := ok
  refine ⟨unique_iff.mp once,fun x => ⟨?_,?_⟩⟩
  · intro h
    exact member_iff.mp (every forward x h)
  · intro h
    exact member_iff.mp (every back x h)

def settled : Async.Promise Job → Bool
  | .settled (.fulfilled (.scalar _)) => true
  | _ => false

-- The promise table is a history. Only the most recent binding of
-- each allocated capability is observable through lookup.
def settledThrough (q : Promises) : Nat → Bool
  | 0 => true
  | n+1 => (q.lookup n).any settled && settledThrough q n

theorem finished_lookup {q n} (h : settledThrough q n = true) :
    ∀ id, id < n → ∃ v, q.lookup id = some (.settled (.fulfilled (.scalar v))) := by
  induction n with
  | zero => intro i lt; contradiction
  | succ n ih =>
    rw [settledThrough,Bool.and_eq_true] at h
    intro i lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with less | rfl
    · exact ih h.2 i less
    have head := h.1
    cases seen : q.lookup i with
    | none => rw [seen] at head; contradiction
    | some promise =>
      rw [seen] at head
      rcases promise with _ | (_ | _)
      · contradiction
      · rename_i v
        cases v with
        | scalar a => exact ⟨a,rfl⟩
        | _ => contradiction
      · contradiction

def Code.names (db : Code) := db.map Prod.fst

def Plan.closed (p : Plan) (db : Code) : Bool :=
  unique (Code.names db) && p.stack.isEmpty && cover (Code.names db) (p.roots.map Prod.fst) &&
  unique p.order

def World.closed (w : World) (db : Code) : Bool :=
  cover (Code.names db) w.started && cover (Code.names db) w.finished &&
  (Code.names db).all (fun x => decide (w.active.pending x = 0)) &&
  w.promises.queue.isEmpty && w.promises.unhandled.isEmpty &&
  settledThrough w.promises w.promises.fresh

structure Closed (db : Code) (p : Plan) (w : World) : Prop where
  sources : (Code.names db).Nodup
  popped : p.stack = []
  visits : Covers (Code.names db) (p.roots.map Prod.fst)
  ranked : p.order.Nodup
  starts : Covers (Code.names db) w.started
  ends : Covers (Code.names db) w.finished
  waits : ∀ x ∈ Code.names db, w.active.pending x = 0
  queue : w.promises.queue = []
  handled : w.promises.unhandled = []
  settledAll : ∀ i, i < w.promises.fresh → ∃ v,
    w.promises.lookup i = some (.settled (.fulfilled (.scalar v)))

theorem complete {db p w} (a : Plan.closed p db = true) (b : World.closed w db = true) :
    Closed db p w := by
  simp only [Plan.closed,Bool.and_eq_true,List.isEmpty_iff] at a
  simp only [World.closed,Bool.and_eq_true,List.isEmpty_iff] at b
  obtain ⟨⟨⟨uniqueNames,popped⟩,visits⟩,order⟩ := a
  obtain ⟨⟨⟨⟨⟨starts,ends⟩,counts⟩,jobs⟩,errors⟩,settledAll⟩ := b
  exact ⟨unique_iff.mp uniqueNames,popped,covered visits,unique_iff.mp order,
    covered starts,covered ends,fun x mem => of_decide_eq_true (every counts x mem),
    jobs,errors,finished_lookup settledAll⟩

def visitBudget (db : Code) :=
  2 * (db.length + (db.map (fun d => d.2.imports.length)).sum) + 2
def jobBudget (db : Code) :=
  db.length + (db.map (fun d => d.2.pauses.length)).sum + 1

def first (p : Plan) : World := {active := p.waiting}

structure Result where
  plan : Plan
  last : World

def run (db : Code) (root : String) : Option Result := do
  let p ← visit db (visitBudget db) {} [.visit root]
  let started ← launch db (first p) p.initial
  let last ← drain db (p.graph db) (jobBudget db) started
  if p.closed db && last.closed db then return ⟨p,last⟩ else none

structure Runs (db : Code) (root : String) (r : Result) : Prop where
  walk : Visits db {} [.visit root] r.plan
  turn : ∃ w, Launches db (first r.plan) r.plan.initial w ∧ Drains db (r.plan.graph db) w r.last
  terminal : Closed db r.plan r.last

theorem ran {db root r} (h : run db root = some r) : Runs db root r := by
  obtain ⟨p,a,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨s,b,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨t,c,h⟩ := Objects.Assign.bind_some_iff.mp h
  by_cases good : (p.closed db && t.closed db) = true
  · simp only [ite_eq_left good] at h
    cases h
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp good
    exact ⟨visited a,⟨s,launched b,drained c⟩,complete d e⟩
  · simp only [ite_eq_right good] at h
    contradiction

theorem Runs.executed {db root r x} (h : Runs db root r) (mem : x ∈ Code.names db) :
    x ∈ r.last.started ∧ x ∈ r.last.finished ∧ r.last.active.pending x = 0 :=
  ⟨(h.terminal.starts.iff x).mp mem,(h.terminal.ends.iff x).mp mem,h.terminal.waits x mem⟩

theorem Launches.unique {db w names u v} (a : Launches db w names u)
    (b : Launches db w names v) : u = v := by
  induction a generalizing v with
  | done => cases b; rfl
  | next head _ ih =>
    cases b with
    | next head' tail =>
      cases Option.some.inj (head.symm.trans head')
      exact ih tail

theorem Drains.unique {db g w u v} (a : Drains db g w u) (b : Drains db g w v) :
    u = v := by
  induction a generalizing v with
  | done empty =>
    cases b with
    | done => rfl
    | step busy _ _ => rw [empty] at busy; contradiction
  | step busy first _ ih =>
    cases b with
    | done empty => rw [empty] at busy; contradiction
    | step busy' head tail =>
      cases busy.symm.trans busy'
      cases Option.some.inj (first.symm.trans head)
      exact ih tail

theorem Runs.unique {db root a b} (first : Runs db root a) (second : Runs db root b) :
    a = b := by
  cases a with
  | mk p t =>
    cases b with
    | mk q u =>
      have same : p = q := first.walk.unique second.walk
      subst q
      obtain ⟨w,begins,exec⟩ := first.turn
      obtain ⟨w',begins',exec'⟩ := second.turn
      cases begins.unique begins'
      have last : t = u := exec.unique exec'
      cases last
      rfl

end JsProof.Test262.ModuleTraversal
