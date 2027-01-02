import JModelFreshSealPrefix

/-! A successful sealing walk is equivalent to a chain of
DefineOwnProperty calls, one per initial key in order. At any split
of the key list the intermediate heap is unique. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SealedFresh
open Test262.FreshSeal
open Objects (Heap ObjectId Object Key)
open Objects.Integrity (Ops ordinary fixed close protect restrict)
open Objects.Integrity.Fresh (Seals post frame resulting)
open ProxyCommit (Stage stage)
open Flow.Integrity (Methods Models visit run operate)
open Flow.Linear (machine)
variable {S : Type} {i target : ObjectId} {o : Object} {p : Product}
  {ops : Ops S} {m : Methods S _root_.Empty _root_.Empty} {h t u : Heap S}
open ProxyKeySequence (Visits then_ok visits)
variable {k : Key} {ks start rest : List Key}

inductive Restricts (m : Methods S _root_.Empty _root_.Empty) (i : ObjectId) :
    Heap S → List Key → Heap S → Prop where
  | finish {h : Heap S} : Restricts m i h [] h
  | step {h u t : Heap S} {k : Key} {ks : List Key} :
      Stage (m.define i k fixed) h true u → Restricts m i u ks t →
      Restricts m i h (k::ks) t

theorem defined : Stage (visit m i k (.set .sealed)) h true t ↔
    Stage (m.define i k fixed) h true t := by
  rw [visit,Flow.Integrity.changeKey,then_ok]
  constructor
  · rintro ⟨flag,u,issued,ok⟩
    have endRun := stage.mp ok
    cases flag <;> cases endRun
    exact issued
  · intro run
    exact ⟨true,t,run,stage.mpr .done⟩

theorem ordered : Visits m i (.set .sealed) h ks true t ↔ Restricts m i h ks t := by
  constructor
  · intro run
    induction ks generalizing h with
    | nil => cases run; exact .finish
    | cons k ks ih =>
      cases run with
      | step hit tail => exact .step (defined.mp hit) (ih tail)
  · intro run
    induction run with
    | finish => exact .finished
    | step hit tail ih => exact .step (defined.mpr hit) ih

theorem cut : Restricts m i h (start ++ rest) t ↔
    ∃ a, Restricts m i h start a ∧ Restricts m i a rest t := by
  induction start generalizing h with
  | nil =>
    constructor
    · exact fun x => ⟨_,.finish,x⟩
    · rintro ⟨_,first,last⟩; cases first;exact last
  | cons k ks ih =>
    constructor
    · intro chain
      cases chain with
      | step hit left =>
        obtain ⟨_,body,last⟩ := ih.mp left
        exact ⟨_,.step hit body,last⟩
    · rintro ⟨_,first,last⟩
      cases first with
      | step hit body => exact .step hit (ih.mpr ⟨_,body,last⟩)

theorem unique (a : Restricts m i h ks t) (b : Restricts m i h ks u) : t = u := by
  induction a generalizing u with
  | finish => cases b;rfl
  | @step h x t k ks hit tail ih =>
    cases b with
    | step other more =>
      have eq := (Flow.Linear.runs_iff.mp (stage.mp hit)).symm.trans
        (Flow.Linear.runs_iff.mp (stage.mp other))
      cases Option.some.inj eq
      exact ih more

end JsProof.JSCert.Registered.SealedFresh
