import Test262AsyncForWriteObserver
import Test262AsyncGenOrder

/-!
A job either leaves the assignment state unchanged, performs the write
with the exact value delivered by the adapter, or observes the consumer's
actual completion. An abrupt write starts AsyncIteratorClose before a
promise callback can observe its rejection reason.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForWrite
open Destructuring (State)
open AsyncForBinding (fault delivered)
open Async (bind_some)

inductive Mark where
  | write | inspect
  deriving Repr, DecidableEq

def mark (j : Job) : Option Mark :=
  match j.1 with
  | .resume _ (some _) => some .write
  | .inspect _ => some .inspect
  | _ => none

def Stage.marks : Stage → List Mark
  | .waiting => []
  | .written .. => [.write]
  | .observed .. => [.write,.inspect]

structure Assigned (strict helpers : Bool) (p : Program) (x : Input) (c t : AsyncGen.World)
    (r : Exit) (d : State) : Prop where
  direct : c.phase = .executing ∧ c.stream = .direct
  result : ∃ id, c.result id = some ⟨wire x.value,false⟩
  assignment : Applied strict helpers p x r d
  scheduled : advance (c.push .resume) d r = some t

structure Inspected (p : Program) (x : Input) (c t : AsyncGen.World) (r : Exit)
    (d final : State) : Prop where
  reaction : ∃ dest result, delivered p.form c r result = true ∧
    observePost p.observer (outside p.argumentsSlot x.outer d) result = some final ∧
    p.observer.listener.notify (c.push .inspect) dest result = some t

inductive Delta (strict helpers : Bool) (p : Program) (s : World) (j : Job) (t : World) :
    Prop where
  | quiet : mark j = none → t.start = s.start → t.stage = s.stage →
      AsyncGen.Segment 0 s.core t.core → Delta strict helpers p s j t
  | wrote {r d} : mark j = some .write → s.stage = .waiting → t.start = s.start →
      t.stage = .written r d → Assigned strict helpers p s.start s.core t.core r d →
      Delta strict helpers p s j t
  | saw {r d final} : mark j = some .inspect → s.stage = .written r d → t.start = s.start →
      t.stage = .observed r d final → Inspected p s.start s.core t.core r d final →
      Delta strict helpers p s j t

variable {strict helpers : Bool} {p : Program} {s t : World} {j : Job}

theorem guard_true {q : Prop} [Decidable q] {u : Unit} (h : guard q = some u) : q := by
  by_cases ok : q
  · exact ok
  · simp only [guard,ok] at h
    cases h

theorem Delta.fromForward (silent : mark j = none) (h : forward p s j = some t) :
    Delta strict helpers p s j t := by
  unfold forward at h
  obtain ⟨_,job,h⟩ := bind_some h
  cases h
  exact .quiet silent rfl rfl (AsyncGen.Segment.fromJob job)

theorem Delta.fromWrite {id reply item}
    (h : resume strict helpers p s id reply = some t) :
    Delta strict helpers p s (.resume id (some item),reply) t := by
  unfold resume at h
  obtain ⟨_,direct,h⟩ := bind_some h
  obtain ⟨_,response,h⟩ := bind_some h
  obtain ⟨_,payload,h⟩ := bind_some h
  cases state : s.stage <;> rw [state] at h
  · obtain ⟨⟨r,d⟩,performed,h⟩ := bind_some h
    obtain ⟨_,next,h⟩ := bind_some h
    cases h
    exact .wrote rfl state rfl rfl ⟨guard_true direct,⟨id,guard_true payload⟩,
      applied_iff.mp performed,next⟩
  · cases h
  · cases h

theorem Delta.fromInspect {dest result} (h : inspect p s dest result = some t) :
    Delta strict helpers p s (.inspect dest,result) t := by
  unfold inspect at h
  cases state : s.stage <;> rw [state] at h
  · cases h
  · rename_i r d
    obtain ⟨_,sent,h⟩ := bind_some h
    cases r with
    | error =>
      obtain ⟨_,post,h⟩ := bind_some h
      obtain ⟨_,observed,h⟩ := bind_some h
      cases h
      exact .saw rfl state rfl rfl ⟨dest,result,guard_true sent,post,observed⟩
    | ok u =>
      cases u
      obtain ⟨_,_,h⟩ := bind_some h
      obtain ⟨_,post,h⟩ := bind_some h
      obtain ⟨_,observed,h⟩ := bind_some h
      cases h
      exact .saw rfl state rfl rfl ⟨dest,result,guard_true sent,post,observed⟩
  · cases h

theorem handled (h : handle strict helpers p s j = some t) : Delta strict helpers p s j t := by
  obtain ⟨tag,result⟩ := j
  cases tag with
  | resume id item =>
    cases item with
    | some => exact .fromWrite h
    | none => exact .fromForward rfl h
  | inspect => exact .fromInspect h
  | unwrap | closed | done => exact .fromForward rfl h
  | _ => cases h

theorem Delta.order (h : Delta strict helpers p s j t) :
    t.stage.marks = s.stage.marks ++ (mark j).toList := by
  cases h with
  | quiet m _ same => rw [m,same]; exact (List.append_nil _).symm
  | wrote m before _ after | saw m before _ after => rw [m,before,after]; rfl

theorem Delta.input (h : Delta strict helpers p s j t) : t.start = s.start := by
  cases h <;> assumption

end JsProof.Test262.AsyncForWrite
