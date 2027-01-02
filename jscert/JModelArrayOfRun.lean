import JModelArrayOfObserve

/-!
The handler receives the exact site, status and post-operation store.
Distinguish a locked receiver's TypeError at index zero from a throw
during construction, definition or the final length assignment.
The next call sees the post-observation heap, including helper deletion.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayOfVM
open Objects Test262
open ArrayOf (State Memory Builder Trial Expected)
open Flow.Linear (Code store insist)
open Iteration.ArrayOf (End Site)
variable {p : Trial} {h t z : Memory} {out : End State} {calls : List Trial}

def respond (p : Trial) (site : Site) (status : Objects.Completion V) : Code Memory Unit :=
  .read fun h => insist (!h.extra.bad) <|
    match status with
    | .normal (.object i) => insist (decide (site = .complete) && h.extra.raised.isNone) (inspect p i)
    | .typeError =>
      match p.check with
      | .throws .typeError =>
        insist (decide ((p.builder = .sealed ∨ p.builder = .fixed) ∧
          site = .index 0 ∧ h.extra.raised = none)) (.done ())
      | _ => .blocked "unexpected TypeError"
    | .throwValue (.object e) =>
      match p.check with
      | .throws .testError =>
        insist (decide (ArrayOf.origin p.builder = some site ∧ h.extra.raised = some (site,e) ∧
          h.node e = some {prototype := some ArrayOf.errorProto})) (.done ())
      | _ => .blocked "unexpected throw"
    | _ => .blocked "unexpected completion"

theorem respond_effect (p site status h) : store (respond p site status) h =
    ArrayOf.responds p.builder p.check ⟨site,status,h⟩ := by
  unfold respond ArrayOf.responds
  rw [Flow.Linear.store_read,guard_store]
  apply Flow.Linear.continue_eq
  intro _
  cases status with
  | normal v =>
    cases v with
    | object i =>
      dsimp only
      rw [guard_store,inspect_effect]
    | _ => rfl
  | typeError =>
    cases p.check with
    | throws err =>
      cases err with
      | typeError => exact guard_store _ _ _
      | _ => rfl
    | _ => rfl
  | throwValue v =>
    cases v with
    | object e =>
      cases p.check with
      | throws err =>
        cases err with
        | testError => exact guard_store _ _ _
        | _ => rfl
      | _ => rfl
    | _ => rfl

def call (p : Trial) : Code Memory Unit :=
  (prepare p).bind fun _ =>
    (invoke (methods p.builder) p.builder.ctor p.values).bind fun answer =>
      respond p answer.1 answer.2

def program : List Trial → Code Memory Unit
  | [] => .done ()
  | p :: tail => (call p).bind fun _ => program tail

def Ran (calls : List Trial) (h t : Memory) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program calls) h)
    (Flow.VM.start (.done ()) t)

theorem call_effect (p h) : store (call p) h = p.run h := by
  rw [call,Flow.Linear.store_then,prepare_effect,Trial.run]
  apply Flow.Linear.continue_eq
  intro u
  rw [Flow.Linear.store_bind,invoke_effect (models _)]
  cases Iteration.ArrayOf.run (ArrayOf.ops p.builder) u p.builder.ctor p.values with
  | none => rfl
  | some answer => cases answer; exact respond_effect ..

theorem effect (calls h) : store (program calls) h = ArrayOf.runAll calls h := by
  induction calls generalizing h with
  | nil => rfl
  | cons p ps ih =>
    rw [program,Flow.Linear.store_then,call_effect,ArrayOf.runAll]
    exact Flow.Linear.continue_eq ih

theorem ran_iff : Ran calls h z ↔ ArrayOf.Ran calls h z := by
  rw [Ran,Flow.Linear.store_trace,effect,ArrayOf.run_iff]

def Observed (p : Trial) (out : End State) (z : Memory) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (respond p out.site out.status) out.heap)
    (Flow.VM.start (.done ()) z)

theorem observed_iff : Observed p out z ↔ ArrayOf.Answer p.builder p.check out z := by
  cases out
  rw [Observed,Flow.Linear.store_trace,respond_effect]
  exact ArrayOf.answer_iff

def TrialRun (p : Trial) (h z : Memory) :=
  ∃ t out, Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (prepare p) h)
      (Flow.VM.start (.done ()) t) ∧
    Run (methods p.builder) t p.builder.ctor p.values out ∧ Observed p out z

theorem trial_iff : TrialRun p h z ↔ ArrayOf.Checked p h z := by
  refine exists_congr fun t => exists_congr fun out =>
    and_congr ?_ (and_congr (run_iff (models _)) observed_iff)
  rw [Flow.Linear.store_trace,prepare_effect]

theorem cons : Ran (p :: calls) h z ↔ ∃ t, TrialRun p h t ∧ Ran calls t z := by
  rw [ran_iff]
  constructor
  · intro ok
    cases ok with
    | cons hit rest => exact ⟨_,trial_iff.mpr hit,ran_iff.mpr rest⟩
  · rintro ⟨_,hit,rest⟩
    exact .cons (trial_iff.mp hit) (ran_iff.mp rest)

theorem split {before after : List Trial} :
    Ran (before ++ p :: after) h z ↔
      ∃ u v, Ran before h u ∧ TrialRun p u v ∧ Ran after v z := by
  induction before generalizing h with
  | nil =>
    rw [List.nil_append,cons]
    constructor
    · rintro ⟨v,step,tail⟩
      exact ⟨h,v,ran_iff.mpr .nil,step,tail⟩
    · rintro ⟨u,v,empty,step,tail⟩
      cases ran_iff.mp empty
      exact ⟨v,step,tail⟩
  | cons q qs ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨mid,head,tail⟩
      obtain ⟨u,v,past,step,rest⟩ := ih.mp tail
      exact ⟨u,v,cons.mpr ⟨mid,head,past⟩,step,rest⟩
    · rintro ⟨u,v,past,step,rest⟩
      obtain ⟨mid,head,tail⟩ := cons.mp past
      exact ⟨mid,head,ih.mpr ⟨u,v,tail,step,rest⟩⟩

end JsProof.JSCert.Registered.ArrayOfVM
