import FlowEvalMetaSite
import Test262EvalMetaReject

/-!
Allocate and inspect a syntax error only after a complete failing
context check. A successful constructor read preserves the allocated
heap because the projected call dispatcher rejects every unexpected
getter. The current heap is used to save the caught value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalMetaComposition
open Flow.Linear
open GeneratorMeta (V key num str ascii)
open Values (Text)
open EvalScopes (Call)
open EvalMeta (Heap Frame Memory Body SiteInfo initial inner unexpected syntaxCtor targetId
  homeId methodId home mark save)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {h t u : Heap} {caller strict direct : Bool} {text name : Text} {v : V}
  {site : SiteInfo} {b : Body} {c : Call} {out : EvalResult.Completion}
open EvalMeta (Attempt Handler fault delivered reset Blocked)
variable {a other : Attempt}


open AnnexIteration (read read_iff)
open EvalBaseComposition (fresh)

theorem normal_unchanged {base k receiver fuel}
    (hit : Objects.Get unexpected h base k receiver fuel (.normal v,t)) : t = h := by
  obtain ⟨_,_,seen⟩ := hit
  generalize Option.map _ _ = desc at seen
  cases seen <;> rfl

theorem reading {A : Type} {k : Heap → Code Heap A} {a : A} :
    Trace (.read k) h a t ↔ Trace (k h) h a t :=
  Flow.VM.execution_iff.trans (Flow.Runs.read_iff.trans Flow.VM.execution_iff.symm)

theorem allocating {A : Type} {o : Objects.Object} {k : Nat → Code Heap A} {a : A} :
    Trace ((fresh o).bind k) h a t ↔
      Trace (k (h.allocate o).1) (h.allocate o).2 a t :=
  Flow.VM.execution_iff.trans
    (Flow.OrdinaryAccess.allocated.trans Flow.VM.execution_iff.symm)

def saveCaught (handler : Handler) (i : Nat) : Code Heap Unit :=
  if handler = .caught then modify (fun h => save h (.object i)) else .done ()

theorem saved (handler : Handler) (h : Heap) :
    Trace (saveCaught handler (h.allocate fault).1) (h.allocate fault).2 ()
      (delivered handler h) := by
  cases handler <;> exact trace_iff.mpr rfl

def inspect (handler : Handler) (i : Nat) : Code Heap Unit :=
  .read fun t =>
    (read unexpected i (key "constructor") (.object i) t.nodes.length).bind fun
      | .normal ctor =>
        require (ctor = .object syntaxCtor) <| .read fun u =>
          insist (!u.extra.marker && !u.extra.called) (saveCaught handler i)
      | _ => .blocked "syntax error prototype lookup failed"

def raise (handler : Handler) : Code Heap Unit :=
  (fresh fault).bind (inspect handler)

theorem inspect_iff {handler i} :
    Trace (inspect handler i) h () t ↔
      Objects.Get unexpected h i (key "constructor") (.object i) h.nodes.length
        (.normal (.object syntaxCtor),h) ∧ (!h.extra.marker && !h.extra.called) = true ∧
      Trace (saveCaught handler i) h () t := by
  rw [inspect,reading,bind_iff]
  constructor
  · rintro ⟨status,u,look,rest⟩
    cases status with
    | normal ctor =>
      have hit := read_iff.mp look
      cases normal_unchanged hit
      obtain ⟨rfl,k⟩ := require_iff.mp (Flow.VM.execution_iff.mp rest)
      rw [Flow.Runs.read_iff] at k
      cases bit : (!h.extra.marker && !h.extra.called) with
      | false => rw [bit] at k;cases k
      | true =>
        rw [bit] at k
        exact ⟨hit,rfl,Flow.VM.execution_iff.mpr k⟩
    | _ => cases (trace_iff.mp rest)
  · rintro ⟨hit,clean,last⟩
    refine ⟨_,_,read_iff.mpr hit,Flow.VM.execution_iff.mpr (require_iff.mpr ⟨rfl,?_⟩)⟩
    rw [Flow.Runs.read_iff,clean]
    exact Flow.VM.execution_iff.mp last

def reject (caller : Bool) (a : Attempt) : Code Heap Unit :=
  (run a.kind.env caller a.call).bind fun
    | .syntaxError => raise a.handler
    | _ => .blocked "early syntax error expected"

theorem reject_iff : Trace (reject caller a) h () t ↔ Blocked a h t := by
  rw [reject,bind_iff]
  constructor
  · rintro ⟨c,u,parsed,rest⟩
    cases c with
    | syntaxError =>
      obtain ⟨rfl,reason⟩ := syntax_iff.mp parsed
      rw [raise,allocating,inspect_iff] at rest
      obtain ⟨look,clean,last⟩ := rest
      exact ⟨reason,⟨_,look⟩,clean,(AnnexEvalComposition.unique last (saved ..)).2⟩
    | _ => cases (trace_iff.mp rest)
  · intro w
    refine ⟨.syntaxError,h,syntax_iff.mpr ⟨rfl,w.reason⟩,?_⟩
    obtain ⟨u,hit⟩ := w.error
    cases normal_unchanged hit
    rw [w.result]
    change Trace (raise a.handler) h () _
    rw [raise,allocating,inspect_iff]
    exact ⟨hit,w.clean,saved ..⟩

theorem before_body (run : Trace (reject caller a) h () t) :
    (∃ b, EvalMeta.Recovered a.source b) ∧
      Trace (EvalMetaComposition.run a.kind.env caller a.call) h .syntaxError h ∧
      t.extra.marker = false ∧ t.extra.called = false := by
  obtain ⟨source,early,noEffects⟩ := (reject_iff.mp run).early caller
  exact ⟨source,run_iff.mpr early,noEffects⟩

def twice (caller : Bool) (a other : Attempt) : Code Heap Unit :=
  (reject caller a).bind fun _ => (modify reset).bind fun _ => reject caller other

theorem twice_iff : Trace (twice caller a other) h () t ↔
    ∃ u, Blocked a h u ∧ Blocked other (reset u) t ∧
      (h.allocate fault).1 ≠ ((reset u).allocate fault).1 := by
  rw [twice,then_iff]
  apply exists_congr;intro u
  rw [reject_iff]
  apply and_congr_right;intro first
  rw [Trace,store_trace,store_prefix (modify_eq ..),←store_trace]
  exact reject_iff.trans (by
    exact ⟨fun second => ⟨second,EvalMeta.two_errors first second⟩,And.left⟩)

end JsProof.Test262.EvalMetaComposition
