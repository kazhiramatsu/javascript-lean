import JSourcePipeContract

/-!
The caller sees the linked module, receiver, first alias, call count
and input. Every subsequent argument is obtained from the preceding
Flow call. An empty pipeline returns its input.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipe
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {ps qs : List Package} {p : Package} {i j n : Nat}
  {m : Flow.Module} {cs : Flow.Contracts} {subject v : Flow.Val}

def program (m : Flow.Module) (subject : Flow.Val) : Nat → Nat → Flow.Val → Flow.Action Flow.Val
  | _, 0, x => Flow.Act.pure x
  | i, count+1, x =>
    Flow.Act.bind (Flow.call m (label i) [x] subject) fun y =>
      program m subject (i+1) count y

theorem Linked.run (h : Linked m cs i ps) (subject x : Flow.Val) (s : Flow.World) :
    Flow.Runs (Flow.guarded m cs) (program m subject i ps.length x) s (.ok (apply ps x)) s := by
  induction ps generalizing i x with
  | nil => exact .done
  | cons p ps ih =>
    have first : Row m cs i p := h (j := 0) rfl
    rw [List.length_cons,program]
    exact Flow.Runs.bind_iff.mpr ⟨_,_,first.run subject [x] s,ih h.tail (p.output x)⟩

theorem Linked.guarded_iff (h : Linked m cs i ps) (subject x : Flow.Val) (s t : Flow.World)
    (q : Flow.Reply) :
    Flow.Runs (Flow.guarded m cs) (program m subject i ps.length x) s q t ↔
      q = .ok (apply ps x) ∧ t = s := by
  have witness := h.run subject x s
  exact ⟨fun run => run.deterministic witness,fun eq => by rw [eq.1,eq.2]; exact witness⟩

theorem Linked.run_iff (h : Linked m cs i ps) (subject x : Flow.Val) (s t : Flow.World)
    (q : Flow.Reply) :
    Flow.Runs (Flow.system m) (program m subject i ps.length x) s q t ↔
      q = .ok (apply ps x) ∧ t = s := by
  have witness := (h.run subject x s).erase
  exact ⟨fun run => run.deterministic witness,fun eq => by rw [eq.1,eq.2]; exact witness⟩

theorem Linked.allowed (h : Linked m cs i ps) (subject x : Flow.Val) (s : Flow.World)
    {r : Flow.Request} {t : Flow.World}
    (visit : Flow.Visits (Flow.expand m) (program m subject i ps.length x) s r t) :
    Flow.permit m cs r t := by
  have ok : Flow.wp (Flow.guarded m cs) (program m subject i ps.length x) (fun _ _ => True) s :=
    ⟨_,_,h.run subject x s,trivial⟩
  exact (Flow.wp.policy_iff.mp ok).2 r t visit

theorem Linked.terminates (h : Linked m cs i ps) (subject x : Flow.Val) (s : Flow.World) :
    ∃ n, ∀ k ≥ n, Flow.run (Flow.expand m) k (program m subject i ps.length x) s =
      .done (.ok (apply ps x)) s := by
  have ok : Flow.wp (Flow.guarded m cs) (program m subject i ps.length x)
      (fun q t => q = .ok (apply ps x) ∧ t = s) s := ⟨_,_,h.run subject x s,rfl,rfl⟩
  obtain ⟨n,large⟩ := ok.executable.1
  refine ⟨n,fun k bound => ?_⟩
  obtain ⟨_,_,ran,rfl,rfl⟩ := large k bound
  exact ran

end JsProof.JSCert.Source.Pipe

#print axioms JsProof.JSCert.Source.Pipe.Linked.run
#print axioms JsProof.JSCert.Source.Pipe.Linked.guarded_iff
#print axioms JsProof.JSCert.Source.Pipe.Linked.run_iff
#print axioms JsProof.JSCert.Source.Pipe.Linked.allowed
#print axioms JsProof.JSCert.Source.Pipe.Linked.terminates
