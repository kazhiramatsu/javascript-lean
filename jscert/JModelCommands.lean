import JModelSeries
import FlowLinear
import FlowSeries

/-!
Compile each statement of a deterministic fragment into a separate Flow
action. This removes the proposed intermediate stores of Series.play.
The file proof only needs to relate one statement to one transition.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Commands
open Flow
variable {H L A Q R : Type} {s t u : H} {step : H → L → Option H}
  {edge : H → L → H → Prop} {x : L} {xs ys : List L}
  {sys : System H Q R} {exp : Expansion H Q R}
  {k : Plan H Q R A} {a : A}

def Implements (op : H → L → Option H) (transition : H → L → H → Prop) : Prop :=
  ∀ {h x z}, op h x = some z ↔ transition h x z

def action (op : H → L → Option H) (x : L) : Plan H Q R Unit :=
  .action (fun h => (op h x).map (fun z => ((),z))) "unsupported statement"

def block (op : H → L → Option H) : List L → Plan H Q R Unit :=
  Flow.Series.compile (action op)

theorem action_iff :
    Runs sys (action step x) s () t ↔ step s x = some t := by
  rw [action,Runs.action_iff]
  cases step s x with
  | none => exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
  | some z =>
    constructor
    · intro h; cases h; rfl
    · intro h; cases h; rfl

theorem executes (impl : Implements step edge) :
    Runs sys (block step xs) s () t ↔ Series.Path edge s xs t := by
  unfold block
  induction xs generalizing s with
  | nil => exact Flow.Series.empty.trans Series.empty.symm
  | cons x rest ih =>
    rw [Flow.Series.cons,Series.cons]
    exact exists_congr fun _ => and_congr (action_iff.trans impl) ih

def Trace (op : H → L → Option H) (h : H) (labels : List L) (z : H) :=
  VM.Trace (Linear.expansion (W := H)) (VM.start (block op labels) h)
    (VM.start (.done ()) z)

theorem trace_iff (impl : Implements step edge) :
    Trace step s xs t ↔ Series.Path edge s xs t :=
  VM.execution_iff.trans (executes impl)

theorem split : Trace step s (xs ++ ys) t ↔
    ∃ z, Trace step s xs z ∧ Trace step z ys t :=
  Flow.Series.trace_append

theorem at_call : Trace step s (xs ++ x::ys) t ↔
    ∃ h z, Trace step s xs h ∧ step h x = some z ∧ Trace step z ys t := by
  have impl : Implements step (fun h l z => step h l = some z) := Iff.rfl
  rw [split]
  constructor
  · rintro ⟨h,pre,tail⟩
    obtain ⟨z,hit,post⟩ := Series.cons.mp ((trace_iff impl).mp tail)
    exact ⟨h,z,pre,hit,(trace_iff impl).mpr post⟩
  · rintro ⟨h,z,pre,hit,post⟩
    exact ⟨h,pre,(trace_iff impl).mpr (Series.cons.mpr ⟨z,hit,(trace_iff impl).mp post⟩)⟩

theorem Trace.unique (p : Trace step s xs t) (q : Trace step s xs u) : t = u := by
  have impl : Implements step (fun h l z => step h l = some z) := Iff.rfl
  induction xs generalizing s with
  | nil =>
    exact (Series.empty.mp ((trace_iff impl).mp p)).symm.trans
      (Series.empty.mp ((trace_iff impl).mp q))
  | cons x rest ih =>
    obtain ⟨b,left,tail⟩ := Series.cons.mp ((trace_iff impl).mp p)
    obtain ⟨c,right,more⟩ := Series.cons.mp ((trace_iff impl).mp q)
    cases left.symm.trans right
    exact ih ((trace_iff impl).mpr tail) ((trace_iff impl).mpr more)

theorem blocked (pre : Trace step s xs u) (fail : step u x = none) :
    ¬ Trace step s (xs ++ x::ys) t := by
  intro path
  obtain ⟨h,z,seen,hit,_⟩ := at_call.mp path
  cases pre.unique seen
  cases fail.symm.trans hit

theorem resume (prefixRun : Trace step s xs u) :
    VM.Trace exp (VM.start ((block step xs).bind (fun _ => k)) s) (VM.start (.done a) t) ↔
    VM.Trace exp (VM.start k u) (VM.start (.done a) t) := by
  have impl : Implements step (fun h l z => step h l = some z) := Iff.rfl
  rw [VM.execution_iff,Runs.bind_iff,VM.execution_iff]
  constructor
  · rintro ⟨⟨⟩,b,head,tail⟩
    cases prefixRun.unique ((trace_iff impl).mpr ((executes impl).mp head))
    exact tail
  · exact fun tail => ⟨(),u,(executes impl).mpr ((trace_iff impl).mp prefixRun),tail⟩

theorem from_steps {rel : H → List L → H → Prop}
    (impl : Implements step edge)
    (empty : ∀ {a b}, rel a [] b ↔ a = b)
    (next : ∀ {a l rest b}, rel a (l :: rest) b ↔ ∃ v, edge a l v ∧ rel v rest b) :
    rel s xs t ↔ Trace step s xs t :=
  (Series.by_steps empty next).trans (trace_iff impl).symm

end JsProof.JSCert.Registered.Commands
