import ObjectArrayCallbackScan

/-! The trace evaluator includes the conversion and species paths. A
failed preparation has an empty index trace and retains its final heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayCallback

variable {S : Type}

def run (ops : Ops S) (h : Heap S) (r : Request) (fuel : Nat) : Option (Trail S) :=
  (prepare ops h r).bind fun (out,next) =>
    match out with
    | .typeError => some ⟨.typeError,next,[]⟩
    | .throwValue v => some ⟨.throwValue v,next,[]⟩
    | .normal q => q.scan next q.begin 0 fuel

def invoke (ops : Ops S) (h : Heap S) (r : Request) (fuel : Nat) :
    Option (Outcome S Value) :=
  (run ops h r fuel).map (fun t => (t.result,t.heap))

inductive Executes (ops : Ops S) (h : Heap S) (r : Request) : Trail S → Prop where
  | typeError : prepare ops h r = some (.typeError,t) → Executes ops h r ⟨.typeError,t,[]⟩
  | thrown : prepare ops h r = some (.throwValue e,t) → Executes ops h r ⟨.throwValue e,t,[]⟩
  | ready : prepare ops h r = some (.normal q,t) →
      Visits q t q.begin 0 out → Executes ops h r out

variable {ops : Ops S} {h t : Heap S} {r : Request} {out other : Trail S}
  {fuel : Nat} {q : Loop S}

theorem run_iff :
    run ops h r fuel = some out ↔ Executes ops h r out ∧ out.events.length ≤ fuel := by
  constructor
  · intro hit
    obtain ⟨⟨result,next⟩,prep,search⟩ := Assign.bind_some_iff.mp hit
    cases result with
    | typeError => cases search; exact ⟨.typeError prep,Nat.zero_le _⟩
    | throwValue => cases search; exact ⟨.thrown prep,Nat.zero_le _⟩
    | normal q =>
      obtain ⟨steps,room⟩ := scan_iff.mp search
      exact ⟨.ready prep steps,room⟩
  · rintro ⟨steps,room⟩
    cases steps with
    | ready prep visits => rw [run,prep]; exact visits.run room
    | typeError prep | thrown prep => rw [run,prep]; rfl

theorem Executes.deterministic (a : Executes ops h r out) (b : Executes ops h r other) :
    out = other :=
  Option.some.inj ((run_iff.mpr ⟨a,Nat.le_add_right _ other.events.length⟩).symm.trans
    (run_iff.mpr ⟨b,Nat.le_add_left _ out.events.length⟩))

theorem invoke_iff {result : Outcome S Value} :
    invoke ops h r fuel = some result ↔
    ∃ tr, Executes ops h r tr ∧ tr.events.length ≤ fuel ∧ (tr.result,tr.heap) = result := by
  constructor
  · intro reached
    obtain ⟨tr,search,eq⟩ := Assign.map_some reached
    obtain ⟨steps,room⟩ := run_iff.mp search
    exact ⟨tr,steps,room,eq⟩
  · rintro ⟨tr,steps,room,rfl⟩
    rw [invoke,run_iff.mpr ⟨steps,room⟩]
    rfl

theorem empty (prepared : prepare ops h r = some (.normal q,t)) (zero : q.length = 0) :
    run ops h r fuel = some ⟨q.finish q.begin,t,[]⟩ := by
  apply run_iff.mpr
  refine ⟨.ready prepared (.done ?_),Nat.zero_le _⟩
  rw [zero]
  exact Nat.lt_irrefl _

theorem short_circuit {step : Tick S} {result : Completion Value}
    (prepared : prepare ops h r = some (.normal q,t)) (start : 0 < q.length)
    (first : q.tick t q.begin 0 = some step) (stop : nextStep step.result = .finish result) :
    run ops h r (fuel+1) = some ⟨result,step.heap,[step.event]⟩ :=
  run_iff.mpr ⟨.ready prepared (.stop start first stop),Nat.succ_le_succ (Nat.zero_le _)⟩

end JsProof.Objects.ArrayCallback
