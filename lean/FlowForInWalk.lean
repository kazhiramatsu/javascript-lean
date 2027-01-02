import FlowLinearStore
import ObjectForInWalk

/-! Ordinary for-in iteration with effectful loop bodies. The iterator
may skip duplicate, hidden or removed keys. Each emitted key runs the
body before the next step reads its descriptor from the current heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ForInLoop
open Objects (Heap)
open Objects.ForIn (Body Cursor Walk step run)
open Linear (Code effect fetch store)
open Values (Text)
variable {S : Type} {h t : Heap S} {c : Cursor} {ks : List Text}

abbrev Actions (S : Type) := Text → Code (Heap S) Unit

def walk (body : Actions S) : Nat → Cursor → Code (Heap S) (List Text)
  | 0,_ => .blocked "for-in exhausted its step bound"
  | n+1,c => .read fun h => fetch (step h c) fun
    | .done => .done []
    | .skip next => walk body n next
    | .emit key next =>
      (body key).bind fun _ =>
        (walk body n next).bind fun rest => .done (key::rest)

def Models (actions : Actions S) (body : Body S) :=
  ∀ k h, store (actions k) h = body k h

variable {actions : Actions S} {body : Body S}

theorem walk_effect (ok : Models actions body) (n : Nat) (c : Cursor) (h : Heap S) :
    effect (walk actions n c) h = run body n h c := by
  induction n generalizing h c with
  | zero => rfl
  | succ n ih =>
    rw [walk,effect,Linear.lookup,run]
    cases step h c with
    | none => rfl
    | some progress =>
      cases progress with
      | done => rfl
      | skip next => exact ih next h
      | emit key next =>
        dsimp only [Bind.bind,Option.bind]
        rw [Linear.resume,ok key]
        cases body key h with
        | none => rfl
        | some u =>
          dsimp only [Bind.bind,Option.bind]
          rw [Linear.sequence,ih]
          cases run body n u next with
          | none => rfl
          | some pair => cases pair; rfl

def Completed (actions : Actions S) (h : Heap S) (c : Cursor) (ks : List Text) (t : Heap S) :=
  ∃ n, VM.Trace Linear.expansion (VM.start (walk actions n c) h) (VM.start (.done ks) t)

theorem completed_iff (ok : Models actions body) :
    Completed actions h c ks t ↔ Walk body h c ks t := by
  refine Iff.trans ?_ Objects.ForIn.run_iff
  exact exists_congr fun n => Linear.trace_iff.trans (by rw [walk_effect ok])

def compile (body : Body S) : Actions S := fun k => .read fun h =>
  fetch (body k h) fun t => .write t (.done ())

theorem models (body : Body S) : Models (compile body) body := by
  intro k h
  rw [compile,Linear.store_read,Linear.store_fetch]
  cases body k h <;> rfl

theorem no_duplicates (ran : Completed actions h c ks t) : ks.Nodup :=
  ((completed_iff (body:=fun k => store (actions k)) (fun _ _ => rfl)).mp ran).once

end JsProof.Flow.ForInLoop
