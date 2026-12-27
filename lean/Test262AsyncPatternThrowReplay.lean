import Test262AsyncPatternThrowObservation

/-!
Replay the assertions after a catch using the same heap. Once a synchronous
generator has completed, any finite number of next probes is inert.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncPatternThrow
open Destructuring (Action Sequence global test resume readName advanceGenerator
  failWith unsupported cellAt need normal_bind checked)

def mark (s : Store) := {s.push .asserted with checks := s.checks + 1}
def outer (s : Store) := {mark s with locals := []}

def recorded : Nat → Store → Store
  | 0,s => s
  | n+1,s => recorded n (mark s)

theorem recorded_state (n : Nat) (s : Store) :
    (recorded n s).globals = s.globals ∧ (recorded n s).heap = s.heap ∧
    (recorded n s).locals = s.locals ∧ (recorded n s).checks = s.checks + n ∧
    (recorded n s).history = List.replicate n Destructuring.Event.asserted ++ s.history := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨g,h,l,c,r⟩ := ih (mark s)
    refine ⟨g,h,l,?_,?_⟩
    · rw [recorded,c]
      change s.checks + 1 + n = _
      rw [Nat.add_assoc,Nat.add_comm 1 n]
    · rw [recorded,r]
      change _ ++ (.asserted :: s.history) = _
      rw [List.replicate_succ',List.append_assoc]
      rfl

theorem read_global {s : Store} {x : String} {v : Val}
    (clear : s.locals = []) (known : global s x = some v) :
    (readName x).run s = some (.ok v,s) := by
  change (match Destructuring.lookup x s.locals with
    | some (some a) => (pure a : Action Val)
    | some none => failWith .reference
    | none => match global s x with
      | some a => pure a
      | none => if s.reserved.contains x || (Destructuring.lookup x s.routines).isSome then unsupported
        else failWith .reference).run s = _
  rw [clear,known]
  rfl

theorem exhausted {s : Store} {id : Nat}
    (ended : Destructuring.lookup id s.heap = some (.generator none)) :
    (resume id).run s = some (.ok false,s) := by
  have cell : (cellAt id).run s = some (.ok (.generator none),s) := by
    change (need (Destructuring.lookup id s.heap)).run s = _
    rw [ended]
    rfl
  rw [resume,normal_bind cell]
  rfl

theorem Completed.probe {s : Store} {x : String}
    (done : Completed s x) (clear : s.locals = []) :
    (test false (.advance x)).run s = some (.ok (),s) := by
  obtain ⟨id,value,closed⟩ := done
  rw [test,advanceGenerator,normal_bind (read_global clear value)]
  change (resume id >>= fun _ => (pure () : Action Unit)).run s = _
  rw [normal_bind (exhausted closed)]
  rfl

theorem Completed.repeat {s : Store} {x : String}
    (done : Completed s x) (clear : s.locals = []) (n : Nat) :
    Sequence (test false) s (List.replicate n (.advance x)) s := by
  induction n with
  | zero => exact .done
  | succ n ih =>
    rw [List.replicate_succ]
    exact .cons (done.probe clear) ih

theorem one_counter {s : Store} {x : Check}
    (clear : s.locals = []) (h : global s x.1 = some (.num x.2)) :
    (test false (counter x)).run s = some (.ok (),mark s) := by
  rcases x with ⟨key,n⟩
  have actual : (Destructuring.atom (.read key)).run s = some (.ok (.num n),s) :=
    read_global clear h
  rw [counter,test,Destructuring.compare,normal_bind actual]
  change (checked (decide (Destructuring.Value.num n = .num n) == true)).run s = _
  rw [decide_eq_true rfl]
  rfl

theorem counter_history {s : Store} {xs : List Check}
    (clear : s.locals = []) (ok : ∀ x ∈ xs, global s x.1 = some (.num x.2)) :
    Sequence (test false) s (xs.map counter) (recorded xs.length s) := by
  induction xs generalizing s with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.map_cons,List.length_cons,recorded]
    exact .cons (one_counter clear (ok x (List.Mem.head _)))
      (ih (s := mark s) clear (fun y h => ok y (List.Mem.tail _ h)))

def finalState (p : Program) (s : Store) := recorded p.checks.length (outer s)

theorem Observations.replay {p : Program} {s : Store} (h : Observations p s) :
    Sequence (test false) (outer s) p.after (finalState p s) := by
  have tail := counter_history (s := outer s) (xs := p.checks) rfl h.values
  rw [Program.after]
  cases again : p.again with
  | none => exact tail
  | some x =>
    have done : Completed (outer s) x := h.closed x again
    exact .cons (done.probe rfl) tail

end JsProof.Test262.AsyncPatternThrow
