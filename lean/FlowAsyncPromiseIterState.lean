import FlowJobQueue
import FlowSeries
import Test262AsyncPromiseIter

/-! The synchronous state carries the observable iterator effects
    alongside the actual capability ledger. No queued reaction is
    dispatched during this part of the program. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseIterComposition
open Values
open AsyncPromiseIter (Subject Event Op File Failure Attempt Work Ledger Batch Phase)
open Flow (Runs)

abbrev Turn := Async.Job Work
abbrev Log := AsyncPromiseIter.Trace
abbrev Items := Except Failure (List Text)

structure World where
  effects : Log
  batch : Batch

abbrev Code := Flow.Plan World Unit (List Turn)
abbrev System := Flow.System World Unit (List Turn)

def initial : World := ⟨[],{ledger := {}}⟩
def World.ledger (s : World) : Ledger := s.batch.ledger
def World.store (s : World) (ledger : Ledger) : World :=
  {s with batch := {s.batch with ledger}}
def World.emit (s : World) (events : Log) : World :=
  {s with effects := s.effects ++ events}

variable {A B : Type} {m : System} {s t : World} {x : A} {c : Code A}
  {out : Option Ledger} {events : Log}

def demand (o : Option B) (k : B → Code A) : Code A :=
  match o with
  | none => .blocked "unsupported promise input"
  | some b => k b

def emit (events : Log) (k : Code A) : Code A :=
  match events with
  | [] => k
  | e :: more => .read fun w => .write (w.emit [e]) (emit more k)

def record (f : Ledger → Option Ledger) (k : Code A) : Code A :=
  .read fun w => demand (f w.ledger) fun p => .write (w.store p) k

def allocate (k : Code A) : Code A := .read fun w => .write (w.store w.ledger.alloc) k

theorem demand_iff {o : Option B} {k : B → Code A} :
    Runs m (demand o k) s x t ↔ ∃ b, o = some b ∧ Runs m (k b) s x t := by
  cases o with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | some b =>
    exact ⟨fun ok => ⟨_,rfl,ok⟩,fun ⟨_,eq,ok⟩ => Option.some.inj eq ▸ ok⟩

theorem emit_iff : Runs m (emit events c) s x t ↔ Runs m c (s.emit events) x t := by
  induction events generalizing s with
  | nil => simp only [emit,World.emit,List.append_nil]
  | cons e more ih =>
    rw [emit,Runs.read_iff,Runs.write_iff,ih]
    simp only [World.emit,List.append_assoc,List.cons_append,List.nil_append]

def Stage (m : System) (code : Code A) (s : World) (x : A)
    (out : Option Ledger) (events : Log) :=
  ∀ {v t}, Runs m code s v t ↔ x = v ∧ ∃ p, out = some p ∧ t = (s.store p).emit events

theorem Stage.read {k : World → Code A} (ok : Stage m (k s) s x out events) :
    Stage m (.read k) s x out events := fun {_ _} => Runs.read_iff.trans ok

theorem Stage.done : Stage m (.done x) s x (some s.ledger) [] := by
  intro v t
  rw [Runs.done_iff]
  have empty : (s.store s.ledger).emit [] = s := by
    simp only [World.store,World.emit,World.ledger,List.append_nil]
  constructor
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,_,rfl,empty.symm⟩
  · rintro ⟨rfl,p,eq,t⟩
    cases Option.some.inj eq
    exact ⟨rfl,empty.symm.trans t.symm⟩

theorem Stage.emitted (first : Log) (ok : Stage m c (s.emit first) x out events) :
    Stage m (emit first c) s x out (first ++ events) := by
  intro v t
  rw [emit_iff,ok]
  have both (p : Ledger) : ((s.emit first).store p).emit events =
      (s.store p).emit (first ++ events) := by
    simp only [World.emit,World.store,List.append_assoc]
  exact ⟨fun ⟨same,p,a,b⟩ => ⟨same,p,a,b.trans (both p)⟩,
    fun ⟨same,p,a,b⟩ => ⟨same,p,a,b.trans (both p).symm⟩⟩

theorem Stage.allocate (ok : Stage m c (s.store s.ledger.alloc) x out events) :
    Stage m (allocate c) s x out events :=
  fun {_ _} => Runs.read_iff.trans (Runs.write_iff.trans ok)

theorem Stage.record (op : Ledger → Option Ledger) {rest : Ledger → Option Ledger}
    (ok : ∀ p, Stage m c (s.store p) x (rest p) events) :
    Stage m (record op c) s x (op s.ledger >>= rest) events := by
  intro v t
  rw [AsyncPromiseIterComposition.record,Runs.read_iff,demand_iff]
  constructor
  · rintro ⟨p,value,run⟩
    rw [value]
    exact (ok p).mp (Runs.write_iff.mp run)
  · cases got : op s.ledger with
    | none => rintro ⟨_,_,bad,_⟩; cases bad
    | some p => exact fun done => ⟨p,rfl,.write ((ok p).mpr done)⟩

theorem Stage.change (op : Ledger → Option Ledger) :
    Stage m (AsyncPromiseIterComposition.record op (.done x)) s x (op s.ledger) [] := by
  have h : (op s.ledger >>= some) = op s.ledger := by cases op s.ledger <;> rfl
  rw [← h]
  apply Stage.record
  exact fun _ => Stage.done

theorem nested {C : Type} (o : Option A) (f : A → Option B) (g : B → Option C) :
    ((o >>= f) >>= g) = (o >>= fun v => f v >>= g) := by
  cases o <;> rfl

end JsProof.Test262.AsyncPromiseIterComposition
