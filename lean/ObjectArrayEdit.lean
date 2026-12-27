import ObjectArrayEnds

/-! A bounded call reserves the entire edit schedule before starting
its property operations. Preparation can still throw without a schedule.
The unbounded execution judgment is independent of the budget. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayEdit

theorem slice_schedule (p : Plan) (slice : p.method = .slice) :
    p.script = p.copies ++ [.resize p.target p.count] := by
  rw [Plan.script,Plan.changes,slice]

theorem splice_schedule (p : Plan) (splice : p.method = .splice) :
    p.script = p.copies ++ .resize p.target p.count ::
      (p.moves ++ p.deletions ++ placements p.source p.start p.items ++
        [.resize p.source p.finalLength]) := by
  rw [Plan.script,Plan.changes,splice]

end JsProof.Objects.ArrayEdit

namespace JsProof.Objects.ArrayUpdate
open ArrayEdit (Ops Trace Steps perform perform_iff)

inductive Method where
  | cut (m : ArrayEdit.Method)
  | ends (m : ArrayEnds.Method)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Request where
  method : Method
  receiver : Value
  args : List Value
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Plan where
  | cut (p : ArrayEdit.Plan)
  | ends (p : ArrayEnds.Plan)
  deriving Repr, DecidableEq

def Plan.script : Plan → List ArrayEdit.Action
  | .cut p => p.script
  | .ends p => p.script

def Plan.work : Plan → Nat
  | .cut p => p.work
  | .ends p => p.work

def Plan.answer : Plan → Value
  | .cut p => .object p.target
  | .ends p => p.answer

theorem work_exact (p : Plan) : p.script.length = p.work := by
  cases p with
  | cut a => exact ArrayEdit.work_exact a
  | ends a => exact ArrayEnds.work_exact a

variable {S : Type}

def prepare (ops : Ops S) (h : Heap S) (r : Request) : Option (Outcome S Plan) :=
  match r.method with
  | .cut m => (ArrayEdit.prepare ops h ⟨m,r.receiver,r.args⟩).map (Outcome.map Plan.cut)
  | .ends m => (ArrayEnds.prepare ops h m r.receiver r.args).map (Outcome.map Plan.ends)

theorem cut_setup {ops : Ops S} {h t : Heap S} {m : ArrayEdit.Method}
    {v : Value} {xs : List Value} {p : ArrayEdit.Plan} :
    prepare ops h ⟨.cut m,v,xs⟩ = some (.normal (.cut p),t) ↔
    ArrayEdit.prepare ops h ⟨m,v,xs⟩ = some (.normal p,t) := by
  unfold prepare
  dsimp only
  constructor
  · intro ok
    obtain ⟨⟨result,u⟩,ready,done⟩ := Assign.map_some ok
    cases result with
    | normal => cases done; exact ready
    | _ => cases done
  · intro ready
    rw [ready]
    rfl

theorem ends_setup {ops : Ops S} {h t : Heap S} {m : ArrayEnds.Method}
    {v : Value} {xs : List Value} {p : ArrayEnds.Plan} :
    prepare ops h ⟨.ends m,v,xs⟩ = some (.normal (.ends p),t) ↔
    ArrayEnds.prepare ops h m v xs = some (.normal p,t) := by
  unfold prepare
  dsimp only
  constructor
  · intro ok
    obtain ⟨⟨result,u⟩,ready,done⟩ := Assign.map_some ok
    cases result with
    | normal => cases done; exact ready
    | _ => cases done
  · intro ready
    rw [ready]
    rfl

def outcome (p : Plan) (tr : Trace S) : Outcome S Value :=
  (tr.result.map fun _ => p.answer,tr.heap)

def invoke (ops : Ops S) (h : Heap S) (r : Request) (budget : Nat) :
    Option (Outcome S Value) :=
  (prepare ops h r).bind fun out =>
    Outcome.bind out fun p t =>
      if p.work ≤ budget then (perform ops t p.script).map (outcome p) else none

inductive Executes (ops : Ops S) (h : Heap S) (r : Request) : Outcome S Value → Nat → Prop where
  | typeError : prepare ops h r = some (.typeError,t) → Executes ops h r (.typeError,t) 0
  | thrown : prepare ops h r = some (.throwValue e,t) → Executes ops h r (.throwValue e,t) 0
  | ready : prepare ops h r = some (.normal p,t) → Steps ops t p.script tr →
      Executes ops h r (outcome p tr) p.script.length

variable {ops : Ops S} {h t : Heap S} {r : Request} {p : Plan}
  {out other : Outcome S Value} {budget work amount : Nat}

theorem invoke_iff : invoke ops h r budget = some out ↔
    ∃ n, Executes ops h r out n ∧ n ≤ budget := by
  constructor
  · intro ok
    obtain ⟨⟨result,t⟩,ready,tail⟩ := Assign.bind_some_iff.mp ok
    cases result with
    | typeError => cases tail; exact ⟨0,.typeError ready,Nat.zero_le _⟩
    | throwValue => cases tail; exact ⟨0,.thrown ready,Nat.zero_le _⟩
    | normal p =>
      dsimp only [Outcome.bind] at tail
      split at tail
      · next room =>
        obtain ⟨tr,done,rfl⟩ := Assign.map_some tail
        exact ⟨_,.ready ready (perform_iff.mp done),(work_exact p).symm ▸ room⟩
      · cases tail
  · rintro ⟨n,steps,enough⟩
    cases steps with
    | typeError ready | thrown ready => rw [invoke,ready]; rfl
    | ready ready done =>
      rw [invoke,ready]
      rw [work_exact] at enough
      dsimp only [Option.bind,Outcome.bind]
      rw [ite_eq_left enough,done.result]
      rfl

theorem Executes.deterministic (a : Executes ops h r out work)
    (b : Executes ops h r other amount) : out = other :=
  Option.some.inj ((invoke_iff.mpr ⟨work,a,Nat.le_add_right _ amount⟩).symm.trans
    (invoke_iff.mpr ⟨amount,b,Nat.le_add_left _ work⟩))

theorem refusal (ready : prepare ops h r = some (.normal p,t))
    (large : budget < p.script.length) : invoke ops h r budget = none := by
  rw [invoke,ready]
  rw [work_exact] at large
  exact ite_eq_right (Nat.not_le_of_lt large)

theorem success {v : Value} (done : Executes ops h r (.normal v,t) work) :
    ∃ plan start, prepare ops h r = some (.normal plan,start) ∧
      v = plan.answer ∧
      Steps ops start plan.script ⟨.normal (),t,plan.script⟩ ∧ plan.script.length = work := by
  generalize eq : (Objects.Completion.normal v,t) = out at done
  cases done with
  | typeError | thrown => cases eq
  | @ready before p tr ready steps =>
    obtain ⟨result,after,actions⟩ := tr
    cases result with
    | normal token =>
      cases token
      cases eq
      have visited : actions = p.script := steps.complete rfl
      cases visited
      exact ⟨p,before,ready,rfl,steps,rfl⟩
    | _ => cases eq

end JsProof.Objects.ArrayUpdate
