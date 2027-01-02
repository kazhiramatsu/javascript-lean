import FlowCallbackEntry
import FlowLinearPair
import FlowSeries

/-! Run independent callback examples in source order, preserving
duplicates. Each step installs the designated entry heap, runs every
invocation in the request machine, checks the resulting chronological
trail and restores the caller's frame. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback.Batch
open Objects.ArrayCallback (Trail)
open Linear.Pair (Combined expand left right left_then right_then)

structure Program (C S F : Type) where
  body : Entry.Body S F
  start : C → Objects.Heap S
  call : C → Entry.Code S F (Objects.Completion Val)
  check : C → Trail S → Linear.Code Unit Unit

variable {C S F : Type} {p : Program C S F} {c : C} {xs ys : List C}
abbrev World (S : Type) := Unit × Profile.State S
abbrev Code (S F : Type) := Combined Unit (Profile.State S) (F × Profile.Call) Reply
abbrev Program.system (p : Program C S F) :=
  plain (expand (S:=Unit) (Entry.machine p.body).expand)

def issue (p : Program C S F) (c : C) : Code S F Unit :=
  .read fun old => .write ((),⟨p.start c,[]⟩) <|
    (right (p.call c)).bind fun reply => .read fun w =>
      (left (p.check c ⟨reply,w.2.heap,w.2.log.reverse⟩)).bind fun _ =>
        .write old (.done ())

def Accepted (p : Program C S F) (c : C) (z : Trail S) :=
  VM.Trace (Entry.machine p.body).expand
    (VM.start (p.call c) ⟨p.start c,[]⟩)
    (VM.start (.done z.result) ⟨z.heap,z.events.reverse⟩) ∧
  VM.Trace Linear.expansion (VM.start (p.check c z) ()) (VM.start (.done ()) ())

variable {w t : World S}

theorem issued : Runs p.system (issue p c) w () t ↔
    (∃ z, Accepted p c z) ∧ w = t := by
  rw [issue,Runs.read_iff,Runs.write_iff,right_then]
  constructor
  · rintro ⟨reply,now,ran,more⟩
    obtain ⟨⟨⟩,⟨⟩,ok,last⟩ := left_then.mp (Runs.read_iff.mp more)
    cases Runs.write_iff.mp last
    refine ⟨⟨⟨reply,now.heap,now.log.reverse⟩,VM.execution_iff.mpr ?_,
      Linear.trace_iff.mpr ok⟩,rfl⟩
    dsimp only
    rw [List.reverse_reverse]
    exact ran
  · rintro ⟨⟨z,ran,ok⟩,rfl⟩
    refine ⟨z.result,_,VM.execution_iff.mp ran,.read (left_then.mpr
      ⟨(),(),?_,.write .done⟩)⟩
    dsimp only
    rw [List.reverse_reverse]
    exact Linear.trace_iff.mp ok

def Completed (p : Program C S F) (xs : List C) (w : World S) :=
  VM.Trace p.system.expand (VM.start (Series.compile (issue p) xs) w)
    (VM.start (.done ()) w)

theorem completed_iff : Completed p xs w ↔ ∀ c ∈ xs, ∃ z, Accepted p c z := by
  rw [Completed,VM.execution_iff]
  change Runs p.system _ _ _ _ ↔ _
  induction xs with
  | nil => exact ⟨(fun _ _ mem => nomatch mem),fun _ => .done⟩
  | cons a rest ih =>
    rw [Series.cons]
    constructor
    · rintro ⟨_,head,tail⟩ c mem
      obtain ⟨first,rfl⟩ := issued.mp head
      cases mem with
      | head => exact first
      | tail _ inside => exact ih.mp tail c inside
    · intro all
      exact ⟨w,issued.mpr ⟨all a (.head _),rfl⟩,
        ih.mpr fun c mem => all c (.tail _ mem)⟩

theorem append : Completed p (xs ++ ys) w ↔ Completed p xs w ∧ Completed p ys w := by
  rw [completed_iff,completed_iff,completed_iff]
  constructor
  · exact fun all => ⟨fun c mem => all c (List.mem_append_left _ mem),
      fun c mem => all c (List.mem_append_right _ mem)⟩
  · rintro ⟨first,second⟩ c mem
    exact (List.mem_append.mp mem).elim (first c) (second c)

end JsProof.Flow.Callback.Batch
