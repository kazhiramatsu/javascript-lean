import Test262AsyncAtomicImmediateElements

/-!
All input expressions have already run and yielded primitives. Native Promise.resolve
fulfills each fresh input promise before then appends its element reaction. The
whole nonempty array reaches a FIFO checkpoint before either user callback runs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicImmediate
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (Query Response Probe Environment Responds respond respond_iff admitted
  gate area fmt inspected Good good_iff)

inductive Work where
  | slot (index ignored : Nat)
  | examine
  | signal
  deriving Repr, DecidableEq

abbrev Ledger := Async.State Work
abbrev Job := Async.Job Work

/-- Names 0, 1 and 2 are reserved for the three externally referenced
promises. Further identities alternate input and ignored then capability.
The internal waitAsync capabilities have a disjoint private namespace. -/
def reserved : Ledger := ({} : Ledger).alloc.alloc.alloc

def arrayResult : Async.Outcome := .fulfilled (.object 0)
def unitResult : Async.Outcome := .fulfilled (.scalar .undef)
def failedResult : Async.Outcome := .rejected (.testError 0)
def entry (i ignored : Nat) (x : Datum) : Job := (.slot i ignored,.fulfilled (.scalar x))

def push (s : Ledger) (i : Nat) (x : Datum) : Option Ledger := do
  let ready ← s.alloc.settle s.fresh (.fulfilled (.scalar x))
  ready.alloc.subscribe s.fresh (.slot i ready.fresh)

def pushed (s : Ledger) (i : Nat) (x : Datum) : Ledger :=
  let ready := s.alloc.notify s.fresh [] (.fulfilled (.scalar x))
  {ready.alloc with
    queue := s.queue ++ [entry i (s.fresh+1) x],
    unhandled := s.unhandled.erase s.fresh}

theorem push_eq (s : Ledger) (i : Nat) (x : Datum) : push s i x = some (pushed s i x) := by
  let ready := s.alloc.notify s.fresh [] (.fulfilled (.scalar x))
  have prior : ready.lookup s.fresh = some (.settled (.fulfilled (.scalar x))) :=
    s.alloc.put_here _ _
  have live : s.fresh < ready.fresh := Nat.lt_succ_self _
  rw [push,Async.State.settle_pending s.allocated _ rfl]
  apply repack rfl
  rw [Async.State.subscribe_settled ((ready.alloc_preserves _ live).trans prior)]
  change some {ready.alloc with
      queue := (s.queue ++ []) ++ [entry i (s.fresh+1) x],
      unhandled := s.unhandled.erase s.fresh} = _
  rw [List.append_nil]
  rfl

theorem pushed_keeps (s : Ledger) (i : Nat) (x : Datum) {id : Nat} (old : id < s.fresh) :
    (pushed s i x).lookup id = s.lookup id := by
  let t := s.alloc.notify s.fresh [] (.fulfilled (.scalar x))
  have lt : id < t.fresh := Nat.lt_succ_of_lt old
  change t.alloc.lookup id = _
  rw [t.alloc_preserves _ lt]
  exact (s.alloc.notify_preserves s.fresh id _ _ (Nat.ne_of_gt old)).trans (s.alloc_preserves _ old)

def distribute (s : Ledger) (i : Nat) : List Datum → Option Ledger
  | [] => some s
  | x::xs => do distribute (← push s i x) (i+1) xs

def sequence (i next : Nat) : List Datum → List Job
  | [] => []
  | x::xs => entry i (next+1) x :: sequence (i+1) (next+2) xs

def Pending (s : Ledger) (next : Nat) : List Datum → Prop
  | [] => True
  | _::xs => s.lookup (next+1) = some (.pending []) ∧ Pending s (next+2) xs

theorem Pending.keeps (old : Pending s next xs)
    (same : ∀ j, next < j → Async.State.lookup t j = s.lookup j) : Pending t next xs := by
  induction xs generalizing next with
  | nil => exact True.intro
  | cons _ _ ih =>
    obtain ⟨this,more⟩ := old
    exact ⟨(same _ (Nat.lt_succ_self _)).trans this,
      ih more (fun j large => same j (Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) large))⟩

theorem pushed_ignored (s : Ledger) (i : Nat) (x : Datum) :
    (pushed s i x).lookup (s.fresh+1) = some (.pending []) :=
  (s.alloc.notify s.fresh [] (.fulfilled (.scalar x))).allocated

structure Extends (s t : Ledger) (i : Nat) (xs : List Datum) : Prop where
  fifo : t.queue = s.queue ++ sequence i s.fresh xs
  high : s.fresh ≤ t.fresh
  prior : ∀ j, j < s.fresh → t.lookup j = s.lookup j
  clean : s.unhandled = [] → t.unhandled = []
  pending : Pending t s.fresh xs

theorem distribute_total (s : Ledger) (i : Nat) (xs : List Datum) :
    ∃ t, distribute s i xs = some t ∧ Extends s t i xs := by
  induction xs generalizing s i with
  | nil =>
    exact ⟨s,rfl,(List.append_nil _).symm,Nat.le_refl _,fun _ _ => rfl,id,True.intro⟩
  | cons x xs ih =>
    obtain ⟨t,tail,e⟩ := ih (pushed s i x) (i+1)
    refine ⟨t,?_,?_,?_,?_,?_,?_⟩
    · rw [distribute,push_eq]; exact tail
    · rw [e.fifo]
      change (s.queue ++ [entry i (s.fresh+1) x]) ++ sequence (i+1) (s.fresh+2) xs = _
      rw [List.append_assoc]
      rfl
    · exact Nat.le_trans (Nat.le_add_right _ 2) e.high
    · intro j hj
      exact (e.prior j (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ 2))).trans
        (pushed_keeps s i x hj)
    · intro clear
      exact e.clean (by change s.unhandled.erase s.fresh = []; rw [clear]; rfl)
    · exact ⟨(e.prior _ (Nat.lt_succ_self (s.fresh+1))).trans (pushed_ignored _ _ _),e.pending⟩

def listen (s : Ledger) : Option Ledger := do
  let t ← s.subscribe 0 .examine
  t.subscribe 1 .signal

def launch (xs : List Datum) : Option Ledger := do
  guard (!xs.isEmpty)
  let s ← distribute reserved 0 xs
  listen s

structure Ready (xs : List Datum) (s : Ledger) : Prop where
  inputs : xs.isEmpty = false
  fifo : s.queue = sequence 0 3 xs
  first : s.lookup 0 = some (.pending [.examine])
  second : s.lookup 1 = some (.pending [.signal])
  last : s.lookup 2 = some (.pending [])
  clean : s.unhandled = []
  pending : Pending s 3 xs

theorem launch_total {xs : List Datum} (present : xs.isEmpty = false) : ∃ s, launch xs = some s ∧ Ready xs s := by
  obtain ⟨s,dist,e⟩ := distribute_total reserved 0 xs
  let t := s.put 0 (.pending [.examine])
  let u := t.put 1 (.pending [.signal])
  have a : s.lookup 0 = some (.pending []) := e.prior 0 (by decide)
  have b : t.lookup 1 = some (.pending []) :=
    (s.put_other 0 1 _ (by decide)).trans (e.prior 1 (by decide))
  refine ⟨u,?_,present,e.fifo,?_,t.put_here _ _,?_,e.clean rfl,?_⟩
  · rw [launch,present,dist]
    change listen s = some u
    rw [listen,Async.State.subscribe_pending a]
    exact Async.State.subscribe_pending b _
  · exact (t.put_other 1 0 _ (by decide)).trans (s.put_here _ _)
  · exact (t.put_other 1 2 _ (by decide)).trans
      ((s.put_other 0 2 _ (by decide)).trans (e.prior 2 (by decide)))
  · apply e.pending.keeps
    intro j hj
    have j2 : 1 < j := Nat.lt_trans (show 1 < 3 by decide) hj
    exact (t.put_other 1 j _ (Nat.ne_of_lt j2)).trans
      (s.put_other 0 j _ (Nat.ne_of_lt (Nat.lt_trans (by decide) j2)))

theorem launched (ok : launch xs = some s) : Ready xs s := by
  cases used : xs.isEmpty
  · obtain ⟨_,ran,ready⟩ := launch_total used
    rw [ran] at ok
    cases ok
    exact ready
  · rw [launch,used] at ok
    cases ok

end JsProof.Test262.AsyncAtomicImmediate
