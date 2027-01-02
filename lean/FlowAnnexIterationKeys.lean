import FlowAnnexEvalCells
import ObjectForInWalk

/-!
for-in over an isolated, stable receiver. Every cursor transition
examines that heap. Only emitted names enter the surrounding lexical
body, which threads its own state through the remaining traversal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexIteration
open Objects Flow.Linear
open Values (Text)
open AnnexEvalComposition (Trace)
variable {S H : Type} {s t : S} {h : Heap H}


open Objects.ForIn (Cursor still Walk)

def visits (body : Text → Code S Unit) : List Text → Code S Unit
  | [] => .done ()
  | k::ks => (body k).bind fun _ => visits body ks

def scan (h : Heap H) (body : Text → Code S Unit) : Nat → Cursor → Code S (List Text)
  | 0,_ => .blocked "enumeration budget exhausted"
  | fuel+1,c => fetch (Objects.ForIn.step h c) fun
    | .done => .done []
    | .skip next => scan h body fuel next
    | .emit key next =>
      (body key).bind fun _ =>
        (scan h body fuel next).bind fun ks => .done (key :: ks)

theorem scan_eq (h : Heap H) (body : Text → Code S Unit)
    (fuel : Nat) (c : Cursor) (s : S) :
    effect (scan h body fuel c) s = do
      let (keys,_) ← Objects.ForIn.run still fuel h c
      let t ← store (visits body keys) s
      return (keys,t) := by
  induction fuel generalizing c s with
  | zero => rfl
  | succ n ih =>
    rw [scan,Flow.Linear.lookup,Objects.ForIn.run]
    cases Objects.ForIn.step h c with
    | none => rfl
    | some progress =>
      cases progress with
      | done => rfl
      | skip next => exact ih next s
      | emit k next =>
        dsimp only [Bind.bind,Option.bind,still]
        rw [resume]
        cases run : Objects.ForIn.run still n h next with
        | none =>
          cases store (body k) s with
          | none => rfl
          | some u =>
            dsimp only [Bind.bind,Option.bind]
            rw [sequence,ih,run];rfl
        | some pair =>
          obtain ⟨ks,z⟩ := pair
          dsimp only [Bind.bind,Option.bind,Pure.pure]
          rw [visits,store_then]
          cases store (body k) s with
          | none => rfl
          | some u =>
            dsimp only [Bind.bind,Option.bind]
            rw [sequence,ih,run]
            dsimp only [Bind.bind,Option.bind]
            cases store (visits body ks) u <;> rfl

variable {body : Text → Code S Unit} {keys : List Text} {c : Cursor}

theorem scan_iff :
    (∃ n, Trace (scan h body n c) s keys t) ↔
      Walk still h c keys h ∧ Trace (visits body keys) s () t := by
  constructor
  · rintro ⟨n,done⟩
    rw [Trace,trace_iff,scan_eq] at done
    obtain ⟨⟨ks,z⟩,got,eq⟩ := Objects.ForIn.unpack done
    obtain ⟨u,ran,last⟩ := Objects.ForIn.unpack eq
    cases last
    have walk := Objects.ForIn.sound got
    cases walk.unchanged
    exact ⟨walk,store_trace.mpr ran⟩
  · rintro ⟨walk,rows⟩
    obtain ⟨n,found⟩ := Objects.ForIn.run_iff.mpr walk
    refine ⟨n,?_⟩
    rw [Trace,trace_iff,scan_eq,found]
    dsimp only [Bind.bind,Option.bind]
    rw [store_trace.mp rows];rfl

theorem singleton {key : Text} :
    (∃ n, Trace (scan h body n c) s [key] t) ↔
      Walk still h c [key] h ∧ Trace (body key) s () t := by
  rw [scan_iff,visits,Trace,store_trace,store_then,visits]
  apply and_congr_right
  intro _
  rw [Trace,store_trace]
  cases store (body key) s <;> exact Iff.rfl

end JsProof.Test262.AnnexIteration
