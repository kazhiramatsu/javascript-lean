import FlowTypedSequenceDrive
import FlowTypedArrayVisitsTable

/-! Compile a finite batch with an independently returned heap per
invocation. The entire list admits one common frame bound. Existence of
this bound follows by finite maxima without choosing a bound function. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSequencePlans
open Flow.Linear (Code machine expansion isolate isolate_iff)
open Flow.TypedSequence (Port Models tick drive bounded_iff exact_static)
open Flow (Runs)
open Flow.Events (compile)
open DataViewFlow (Trace)
open Objects.TypedArrays.Static (End Ops Context)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory)
variable {A B S : Type} {xs : List A} {op : A → Code Unit B} {expected : A → B}

theorem batch_iff :
    Trace (compile op xs) () (xs.map expected) () ↔
      ∀ x ∈ xs, Trace (op x) () (expected x) () := by
  induction xs with
  | nil => exact ⟨fun _ _ no => (nomatch no),fun _ => .refl⟩
  | cons x xs ih =>
    rw [Trace,Flow.VM.execution_iff,Flow.Events.cons,List.map_cons]
    constructor
    · rintro ⟨v,⟨⟩,rest,one,more,same⟩
      cases same
      intro y inside
      cases inside with
      | head => exact Flow.VM.execution_iff.mpr one
      | tail _ mem => exact ih.mp (Flow.VM.execution_iff.mpr more) _ mem
    · intro all
      exact ⟨_,(),_,Flow.VM.execution_iff.mp (all x (.head _)),
        Flow.VM.execution_iff.mp (ih.mpr fun y mem => all y (.tail _ mem)),rfl⟩

def Eventually (P : Nat → Prop) := ∃ k, ∀ n, k ≤ n → P n

theorem together {P : A → Nat → Prop} :
    Eventually (fun n => ∀ x ∈ xs, P x n) ↔ ∀ x ∈ xs, Eventually (P x) := by
  constructor
  · rintro ⟨k,ok⟩ x mem
    exact ⟨k,fun n le => ok n le x mem⟩
  · induction xs with
    | nil => exact fun _ => ⟨0,fun _ _ _ no => nomatch no⟩
    | cons x xs ih =>
      intro all
      obtain ⟨k,one⟩ := all x (.head _)
      obtain ⟨j,more⟩ := ih (fun y mem => all y (.tail x mem))
      refine ⟨max k j,?_⟩
      intro n le y inside
      cases inside with
      | head => exact one n (Nat.le_trans (Nat.le_max_left _ _) le)
      | tail _ mem => exact more n (Nat.le_trans (Nat.le_max_right _ _) le) _ mem

theorem eventual_iff {P Q : Nat → Prop} (eq : ∀ n, P n ↔ Q n) :
    Eventually P ↔ Eventually Q :=
  exists_congr fun _ => forall_congr' fun n => forall_congr' fun _ => eq n

theorem batch_bound {drive : Nat → A → Code Unit B} :
    Eventually (fun n => Trace (compile (drive n) xs) () (xs.map expected) ()) ↔
      ∀ x ∈ xs, Eventually (fun n => Trace (drive n x) () (expected x) ()) :=
  (eventual_iff fun _ => batch_iff).trans together

abbrev Report (S : Type) :=
  (Objects.TypedArrays.Static.Phase × Objects.Completion Objects.Value) × Objects.Heap S

def finish (z : End S) : Report S := ((z.phase,z.status),z.heap)

def invoke (port : Port S) (ctx : Context) (ops : Ops S) (h : Objects.Heap S)
    (n : Nat) : Code Unit (Report S) :=
  isolate h (drive (tick port ctx ops) n .start)

theorem invoke_iff {port : Port S} {ctx : Context} {ops : Ops S} {h : Objects.Heap S}
    {out : End S} (ok : Models port ops) :
    Eventually (fun n => Trace (invoke port ctx ops h n) () (finish out) ()) ↔
    Objects.TypedArrays.Static.Runs ctx ops h .start out := by
  have bound (n : Nat) :
      Trace (invoke port ctx ops h n) () (finish out) () ↔
        Objects.TypedArrays.Static.run ctx ops n h .start = some out := by
    rw [invoke,finish,Trace,Flow.Linear.isolate_trace,and_iff_left rfl]
    exact bounded_iff (exact_static ok ctx)
  rw [eventual_iff bound]
  exact ⟨fun ⟨k,hit⟩ => Objects.TypedArrays.Static.sound (hit k (Nat.le_refl _)),
    fun run => run.complete⟩

end JsProof.Test262.TypedSequencePlans
