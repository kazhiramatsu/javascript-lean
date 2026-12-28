import Test262PromiseSpecInvariant

/-!
Match the shadowing association list and the concrete rejection ledger
against an abstract partial map and a predicate for every allocated identity.
-/

set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSpec
open Async (Outcome Job Promise State)
open AsyncEdge (Driver World)
variable {K D : Type}

/-- A concrete layout refines a logical machine. Rejection identity,
multiplicity and reason matter. A reporting order is a separate host choice. -/
structure Represents (s : Async.State K) (m : Machine K) : Prop where
  valid : Valid m
  count : s.fresh = m.fresh
  cells : ∀ i, s.lookup i = m.slot i
  fifo : s.queue = m.queue
  unique : s.unhandled.Nodup
  tracker : ∀ i, i ∈ s.unhandled ↔ m.tracked i

variable {s : Async.State K} {m : Machine K}

theorem empty : Represents ({} : Async.State K) {} :=
  ⟨initial,rfl,fun _ => rfl,rfl,List.nodup_nil,fun _ => ⟨(fun h => nomatch h),False.elim⟩⟩

theorem Represents.pop (rep : Represents s m) {job rest} (eq : m.queue = job :: rest) :
    Represents {s with queue := s.queue.tail} {m with queue := rest} := by
  refine ⟨⟨rep.valid.absent,rep.valid.reason⟩,rep.count,rep.cells,?_,rep.unique,rep.tracker⟩
  change s.queue.tail = rest
  rw [rep.fifo,eq]
  rfl

theorem Represents.clean (rep : Represents s m) : s.unhandled = [] ↔ ∀ i, ¬ m.tracked i := by
  constructor
  · intro eq i bad
    have h := (rep.tracker i).mpr bad
    rw [eq] at h
    cases h
  · intro h
    cases eq : s.unhandled with
    | nil => rfl
    | cons i rest =>
      have mem : i ∈ s.unhandled := by rw [eq]; exact .head _
      exact False.elim (h i ((rep.tracker i).mp mem))

theorem Represents.write (rep : Represents s m) (i : Nat) (p : Promise K) (j : Nat) :
    (s.put i p).lookup j = (m.write i p).slot j := by
  by_cases same : j = i
  · subst j
    exact (s.put_here _ _).trans (ite_eq_left rfl).symm
  · exact (s.put_other i j p (Ne.symm same)).trans ((rep.cells j).trans (ite_eq_right same).symm)

theorem Represents.create (rep : Represents s m) :
    Represents s.alloc {m.write m.fresh (.pending []) with fresh := m.fresh+1} := by
  refine ⟨(Action.create m).valid rep.valid,congrArg Nat.succ rep.count,?_,
    rep.fifo,rep.unique,rep.tracker⟩
  intro j
  change (s.put s.fresh (.pending [])).lookup j = _
  rw [rep.count]
  exact rep.write _ _ _

theorem Represents.watch (rep : Represents s m) {i ks}
    (pending : m.slot i = some (.pending ks)) (k : K) :
    Represents (s.put i (.pending (ks ++ [k]))) (m.write i (.pending (ks ++ [k]))) :=
  ⟨(Action.watch pending k).valid rep.valid,rep.count,rep.write _ _,rep.fifo,rep.unique,rep.tracker⟩

/-- Direct induction avoids any dependency on extensional equality of filters. -/
theorem erase_one {xs : List Nat} (h : xs.Nodup) (i j : Nat) :
    j ∈ xs.erase i ↔ j ≠ i ∧ j ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro impossible; cases impossible
    · rintro ⟨_,impossible⟩; cases impossible
  | cons a xs ih =>
    obtain ⟨absent,ok⟩ := List.nodup_cons.mp h
    by_cases same : a = i
    · subst a
      have yes : (i == i) = true := decide_eq_true (Eq.refl i)
      rw [List.erase_cons,ite_eq_left yes,List.mem_cons]
      constructor
      · exact fun mem => ⟨fun eq => absent (eq ▸ mem),.inr mem⟩
      · rintro ⟨ne,eq|mem⟩
        · exact False.elim (ne eq)
        · exact mem
    · have b : ¬ (a == i) = true := fun eq => same (of_decide_eq_true eq)
      rw [List.erase_cons_tail b,List.mem_cons,ih ok,List.mem_cons]
      constructor
      · rintro (eq | ⟨ne,mem⟩)
        · exact ⟨fun bad => same (eq.symm.trans bad),.inl eq⟩
        · exact ⟨ne,.inr mem⟩
      · rintro ⟨ne,eq|mem⟩
        · exact .inl eq
        · exact .inr ⟨ne,mem⟩

theorem Represents.ready (rep : Represents s m) {i r}
    (settled : m.slot i = some (.settled r)) (k : K) :
    Represents {s with queue := s.queue ++ [(k,r)], unhandled := s.unhandled.erase i}
      {m with queue := m.queue ++ [(k,r)], tracked := fun j => j ≠ i ∧ m.tracked j} := by
  letI : LawfulBEq Nat := {
    rfl := decide_eq_true (Eq.refl _)
    eq_of_beq h := of_decide_eq_true h }
  refine ⟨(Action.ready settled k).valid rep.valid,rep.count,rep.cells,
    congrArg (· ++ [(k,r)]) rep.fifo,rep.unique.erase i,?_⟩
  intro j
  exact (erase_one rep.unique i j).trans (and_congr_right fun _ => rep.tracker j)

theorem Represents.first (rep : Represents s m) {i ks r}
    (pending : m.slot i = some (.pending ks)) (ok : r.supported = true) :
    Represents (s.notify i ks r) {m.write i (.settled r) with
      queue := m.queue ++ ks.map (fun k => (k,r))
      tracked := fun j => (j = i ∧ r.isRejection = true ∧ ks = []) ∨ m.tracked j} := by
  have no : i ∉ s.unhandled := fun h => rep.valid.absent_pending pending ((rep.tracker i).mp h)
  refine ⟨(Action.first pending ok).valid rep.valid,rep.count,rep.write _ _,
    congrArg (· ++ Async.jobs ks r) rep.fifo,?_,?_⟩
  · change (if r.isRejection && ks.isEmpty then i :: s.unhandled else s.unhandled).Nodup
    cases r.isRejection <;> cases ks <;> first | exact rep.unique | exact List.nodup_cons.mpr ⟨no,rep.unique⟩
  · intro j
    change j ∈ (if r.isRejection && ks.isEmpty then i :: s.unhandled else s.unhandled) ↔
      (j = i ∧ r.isRejection = true ∧ ks = []) ∨ m.tracked j
    cases r.isRejection <;> cases ks <;> simp [rep.tracker]

end JsProof.Test262.PromiseSpec
