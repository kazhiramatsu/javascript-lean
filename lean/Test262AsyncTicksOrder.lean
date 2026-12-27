import Test262AsyncTicksMachine

/-!
The two paths are tracked independently of label equality. In particular
identical labels do not hide a missed, repeated, or premature observation.
A compare event captures a prefix after all the source tick reactions.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncTicks
open Values (Text)

def Mark.worker : Mark → Option Observation
  | .work e => some e
  | _ => none

def Mark.clock : Mark → Option Text
  | .tick t => some t
  | _ => none

theorem work_events (es : List Observation) :
    (es.map Mark.work).filterMap Mark.worker = es := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    change x :: (xs.map Mark.work).filterMap Mark.worker = x :: xs
    rw [ih]

theorem work_silent (es : List Observation) :
    (es.map Mark.work).filterMap Mark.clock = [] := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact ih

def extra (p : Program) (done : Bool) : List Observation :=
  if initialWait p.mode p.hook done = .unwrap then [.unwrap done] else []

def segment (p : Program) (done : Bool) : List Observation :=
  lookups p.mode p.hook done ++ extra p done

def prior (p : Program) : Bool → List Observation
  | false => [.before]
  | true => [.before] ++ segment p false ++ [.body]

def Phase.path (p : Program) : Phase → List Observation
  | .waiting _ done .resume => prior p done ++ segment p done
  | .waiting _ done _ => prior p done ++ lookups p.mode p.hook done
  | .fulfilled => prior p true ++ segment p true ++ [.finished]
  | .rejected => prior p false ++ segment p false ++ [.rejected]
  | .recovered => prior p false ++ segment p false ++ [.rejected,.caught]

theorem packet_path {p : Program} {id payload done packet}
    (h : pull p.mode p.hook payload id done = some packet) :
    Phase.path p (.waiting id done packet.wait) = prior p done ++ packet.events := by
  obtain ⟨events,wait⟩ := pull_shape h
  rw [events,wait]
  cases hwait : initialWait p.mode p.hook done with
  | resume =>
    change prior p done ++ (lookups p.mode p.hook done ++ extra p done) = _
    rw [extra,hwait,ite_eq_right (by intro k; cases k),List.append_nil]
  | unwrap | reject => rfl

def Inspected (p : Program) (trace : List Mark) (seen : Option (List Text)) : Prop :=
  ∀ xs, seen = some xs → ∃ left right, trace = left ++ right ∧
    left.filterMap (Mark.text p) = xs ∧ left.filterMap Mark.clock = p.ticks

structure Invariant (p : Program) (s : Cursor) : Prop where
  order : s.trace.filterMap Mark.worker = s.phase.path p
  clock : s.trace.filterMap Mark.clock ++ s.remaining = p.ticks
  seen : Inspected p s.trace s.observed

variable {p : Program} {s : Cursor}

theorem Inspected.extend {trace seen} (h : Inspected p trace seen) (events : List Mark) :
    Inspected p (trace ++ events) seen := by
  intro xs tested
  obtain ⟨left,right,path,actual,ticks⟩ := h xs tested
  exact ⟨left,right ++ events,by rw [path,List.append_assoc],actual,ticks⟩

theorem Invariant.record (h : Invariant p s) {next : Phase} {es : List Observation}
    (step : s.phase.path p ++ es = next.path p) :
    Invariant p (s.record next es) := by
  refine ⟨?_,?_,h.seen.extend _⟩
  · change (s.trace ++ es.map Mark.work).filterMap Mark.worker = next.path p
    rw [List.filterMap_append,h.order,work_events,step]
  · change (s.trace ++ es.map Mark.work).filterMap Mark.clock ++ s.remaining = _
    rw [List.filterMap_append,work_silent,List.append_nil,h.clock]

theorem launched {w : World} (h : launch p = some w) :
    Invariant p w.cursor := by
  unfold launch at h
  obtain ⟨packet,hp,h⟩ := bind_some h
  obtain ⟨_,_,h⟩ := bind_some h
  cases h
  refine ⟨?_,?_,?_⟩
  · change ((.before :: packet.events).map Mark.work).filterMap Mark.worker =
      Phase.path p (.waiting (p.payload+1) false packet.wait)
    rw [work_events,packet_path hp]
    rfl
  · change ((.before :: packet.events).map Mark.work).filterMap Mark.clock ++ p.ticks = _
    rw [work_silent,List.nil_append]
  · exact fun _ h => nomatch h

theorem guard_true {q : Prop} [Decidable q] {u : Unit} (h : guard q = some u) : q := by
  by_cases ok : q
  · exact ok
  · simp only [guard,ok] at h
    cases h

end JsProof.Test262.AsyncTicks
