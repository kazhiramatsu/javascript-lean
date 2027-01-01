import FlowComponent
import Test262Reaction

/-!
A reusable machine for the Test262 FIFO engines. Each step takes the
actual head, removes it before calling the handler, and continues with
the handler's queue. An empty queue alone says nothing about a promise's
settlement or the host verdict.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.QueueComposition
open Reactions (Engine)
open Flow (Runs)
variable {S J : Type}

def expansion (e : Engine S J) : Flow.Expansion S Unit (List J) :=
  fun _ => .read fun s =>
    match e.queue s with
    | [] => .done []
    | j :: _ =>
      .write (e.pop s) (.read fun afterPop =>
        match e.handle afterPop j with
        | none => .blocked "unsupported reaction"
        | some v => .write v (.request () fun tail => .done (j :: tail)))

def drain : Flow.Plan S Unit (List J) (List J) := .send ()
def machine (e : Engine S J) := Flow.plain (expansion e)

variable {e : Engine S J} {s t : S} {seen : List J} {j : J} {js : List J}

theorem enter :
    Runs (machine e) drain s seen t ↔ Runs (machine e) (expansion e ()) s seen t := by
  rw [drain,Runs.send_iff]
  exact ⟨And.right, fun h => ⟨trivial,h⟩⟩

theorem idle (empty : e.queue s = []) :
    Runs (machine e) drain s seen t ↔ [] = seen ∧ s = t := by
  rw [enter,expansion,Runs.read_iff,empty]
  exact Runs.done_iff

theorem busy (head : e.queue s = j :: js) :
    Runs (machine e) drain s seen t ↔
      ∃ u tail, e.handle (e.pop s) j = some u ∧
        Runs (machine e) drain u tail t ∧ j :: tail = seen := by
  rw [enter,expansion,Runs.read_iff,head]
  simp only [Runs.write_iff,Runs.read_iff]
  cases h : e.handle (e.pop s) j with
  | none =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,_,bad,_⟩; cases bad
  | some v =>
    rw [Runs.write_iff,Runs.request_iff]
    constructor
    · rintro ⟨_,tail,_,steps,done⟩
      obtain ⟨same,rfl⟩ := Runs.done_iff.mp done
      exact ⟨v,tail,rfl,enter.mpr steps,same⟩
    · rintro ⟨_,tail,eq,steps,rfl⟩
      cases eq
      exact ⟨trivial,tail,t,enter.mp steps,.done⟩

theorem runs_iff :
    Runs (machine e) drain s seen t ↔ Reactions.Runs e s seen t := by
  constructor
  · intro run
    induction seen generalizing s with
    | nil =>
      cases head : e.queue s with
      | nil =>
        obtain ⟨_,rfl⟩ := (idle head).mp run
        exact .idle head
      | cons =>
        obtain ⟨_,_,_,_,bad⟩ := (busy head).mp run
        cases bad
    | cons j tail ih =>
      cases head : e.queue s with
      | nil => cases ((idle head).mp run).1
      | cons =>
        obtain ⟨u,_,step,rest,same⟩ := (busy head).mp run
        cases same
        exact .next head step (ih rest)
  · intro jobs
    induction jobs with
    | idle h => exact (idle h).mpr ⟨rfl,rfl⟩
    | next h step _ ih => exact (busy h).mpr ⟨_,_,step,ih,rfl⟩

def Executes (e : Engine S J) (s : S) (seen : List J) (t : S) : Prop :=
  Flow.VM.Trace (expansion e) (Flow.VM.start drain s) (Flow.VM.start (.done seen) t)

theorem executes_iff : Executes e s seen t ↔ Reactions.Runs e s seen t :=
  Flow.VM.execution_iff.trans runs_iff

theorem bounded {n : Nat} :
    e.run s n = some t ↔ ∃ seen, Executes e s seen t ∧ seen.length ≤ n := by
  constructor
  · intro h
    obtain ⟨history,ran,len⟩ := Engine.sound h
    exact ⟨_,executes_iff.mpr ran,len⟩
  · rintro ⟨history,ran,len⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le len
    exact (executes_iff.mp ran).replay k

theorem Executes.unique {other : List J} {u : S}
    (left : Executes e s seen t) (right : Executes e s other u) : seen = other ∧ t = u :=
  (executes_iff.mp left).deterministic (executes_iff.mp right)

theorem Executes.budget (ran : Executes e s seen t) (n : Nat) :
    e.run s n = some t ↔ seen.length ≤ n := by
  rw [bounded]
  constructor
  · rintro ⟨other,ok,len⟩
    rw [(ran.unique ok).1]
    exact len
  · exact fun len => ⟨seen,ran,len⟩

theorem Executes.empty (ran : Executes e s seen t) : e.queue t = [] :=
  (executes_iff.mp ran).empty

end JsProof.Test262.QueueComposition
