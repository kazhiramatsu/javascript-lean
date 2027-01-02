import JModelYieldControl

/-!
A prefix may end at a live suspension. Only the last segment needs a closed generator. Each comparison sees the actual heap just after its own call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.YieldControl
open Test262 Objects
open GeneratorControl (V Host)
open GeneratorPause (State)
open GeneratorNext (PlanFor memory)
open Flow (Runs)
open Flow.Linear (Code)
open GeneratorControlComposition (Fits engine)

structure Client (χ S A : Type) where
  protocol : Protocol χ S
  send : A → V
  accepts : A → State χ S → ObjectId → Bool

variable {χ S A : Type} {c : Client χ S A} {s u : State χ S} {a : A} {xs ys : List A}
  {actions : χ → Code S V} {k : PlanFor χ S Unit}

def steps (c : Client χ S A) (k : PlanFor χ S Unit) : List A → PlanFor χ S Unit
  | [] => k
  | a :: xs =>
    (call c.protocol (c.send a)).bind fun i => .read fun t =>
      if c.accepts a t i then steps c k xs else .blocked "result observation"

def closed : PlanFor χ S Unit :=
  .read fun t => match t.phase with
    | .closed => .done ()
    | _ => .blocked "generator still suspended"

theorem closed_iff : Trace actions closed s () u ↔ s.phase = .closed ∧ s = u := by
  rw [execution,closed,Runs.read_iff]
  cases s.phase with
  | closed =>
    exact ⟨fun h => ⟨rfl,(Runs.done_iff.mp h).2⟩,fun ⟨_,eq⟩ => Runs.done_iff.mpr ⟨rfl,eq⟩⟩
  | start | paused =>
    exact ⟨fun h => (by cases h),fun h => (by cases h.1)⟩

theorem cons (ok : Fits c.protocol.host actions) :
    Trace actions (steps c k (a :: xs)) s () u ↔
      ∃ i t, Called c.protocol s (c.send a) i t ∧ c.accepts a t i = true ∧
        Trace actions (steps c k xs) t () u := by
  rw [execution,steps,Runs.bind_iff]
  constructor
  · rintro ⟨i,t,h,g⟩
    rw [Runs.read_iff] at g
    cases eq : c.accepts a t i with
    | false => rw [eq] at g; cases g
    | true =>
      rw [eq] at g
      exact ⟨i,t,(call_iff ok).mp h,eq,execution.mpr g⟩
  · rintro ⟨i,t,h,eq,more⟩
    refine ⟨i,t,(call_iff ok).mpr h,Runs.read_iff.mpr ?_⟩
    rw [ite_eq_left eq]
    exact execution.mp more

def Part (c : Client χ S A) (s : State χ S) (xs : List A) (u : State χ S) :=
  Trace c.protocol.methods (steps c (.done ()) xs) s () u

def Full (c : Client χ S A) (s : State χ S) (xs : List A) (u : State χ S) :=
  Trace c.protocol.methods (steps c closed xs) s () u

theorem part_empty : Part c s [] u ↔ s = u := by
  rw [Part,steps,execution,Runs.done_iff,and_iff_right rfl]

theorem sequence :
    Trace c.protocol.methods (steps c k (xs ++ ys)) s () u ↔
      ∃ t, Part c s xs t ∧ Trace c.protocol.methods (steps c k ys) t () u := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro h
      exact ⟨s,part_empty.mpr rfl,h⟩
    · rintro ⟨t,h,g⟩; obtain rfl := part_empty.mp h; exact g
  | cons a xs ih =>
    rw [List.cons_append,cons c.protocol.fits]
    constructor
    · rintro ⟨i,t,h,check,rest⟩
      obtain ⟨m,before,after⟩ := ih.mp rest
      exact ⟨m,(cons c.protocol.fits).mpr ⟨i,t,h,check,before⟩,after⟩
    · rintro ⟨m,before,after⟩
      obtain ⟨i,t,h,check,rest⟩ := (cons c.protocol.fits).mp before
      exact ⟨i,t,h,check,ih.mpr ⟨m,rest,after⟩⟩

theorem append : Full c s (xs ++ ys) u ↔ ∃ t, Part c s xs t ∧ Full c t ys u :=
  sequence

theorem completed (h : Full c s xs u) : u.phase = .closed := by
  obtain ⟨v,_,endRun⟩ := append.mp (show Full c s (xs ++ []) u from by
    rw [List.append_nil]; exact h)
  obtain ⟨eq,rfl⟩ := closed_iff.mp endRun
  exact eq

end JsProof.JSCert.Registered.YieldControl
