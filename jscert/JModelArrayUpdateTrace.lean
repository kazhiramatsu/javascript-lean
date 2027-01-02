import JModelArrayMethods

/-!
An edit reserves the length of its entire script, even if an early
write fails. Characterize the reservation by the exact threshold for
any terminal VM trace. The committed action list can be strictly shorter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.UpdateTrace
open Flow
open Objects.ArrayUpdate (Executes)
open Objects.ArrayEdit (Ops Action)
variable {S : Type} {ops : Ops S} {h t : Objects.Heap S} {r : Objects.ArrayUpdate.Request}
  {out other : Objects.Outcome S Objects.Value} {n m : Nat}

def Run (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArrayUpdate.Request) (cap : Nat)
    (out : Objects.Outcome S Objects.Value) :=
  VM.Trace Linear.expansion
    (VM.start (EditSchedule.invoke (ArrayMethods.edit ops) r cap) h)
    (VM.start (.done out.1) out.2)

theorem run_iff : Run ops h r m out ↔ ∃ n, Executes ops h r out n ∧ n ≤ m :=
  ArrayMethods.edit_iff

def Exact (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArrayUpdate.Request)
    (out : Objects.Outcome S Objects.Value) (n : Nat) :=
  ∀ cap other, Run ops h r cap other ↔ other = out ∧ n ≤ cap

theorem reserved (exec : Executes ops h r out n) (run : Run ops h r m other) : n ≤ m := by
  have hit := Objects.ArrayUpdate.invoke_iff.mpr (run_iff.mp run)
  cases exec with
  | typeError | thrown => exact Nat.zero_le _
  | ready start _ =>
    apply Nat.le_of_not_lt
    intro short
    rw [Objects.ArrayUpdate.refusal start short] at hit
    cases hit

theorem exact_iff : Exact ops h r out n ↔ Executes ops h r out n := by
  constructor
  · intro all
    obtain ⟨k,exec,small⟩ := run_iff.mp ((all n out).mpr ⟨rfl,Nat.le_refl _⟩)
    have large := ((all k out).mp (run_iff.mpr ⟨k,exec,Nat.le_refl _⟩)).2
    cases Nat.le_antisymm small large
    exact exec
  · intro exec cap other
    constructor
    · intro ran
      obtain ⟨_,next,_⟩ := run_iff.mp ran
      exact ⟨next.deterministic exec,reserved exec ran⟩
    · rintro ⟨rfl,room⟩
      exact run_iff.mpr ⟨n,exec,room⟩

def Walk (ops : Ops S) (h : Objects.Heap S) (xs : List Action) (tr : Objects.ArrayEdit.Trace S) :=
  VM.Trace Linear.expansion (VM.start (EditSchedule.walk (ArrayMethods.edit ops) xs) h)
    (VM.start (.done tr) tr.heap)

theorem walk_iff {xs tr} : Walk ops h xs tr ↔ Objects.ArrayEdit.Steps ops h xs tr := by
  unfold Walk
  rw [EditSchedule.walked (ArrayMethods.edit_ok _)]
  exact ⟨And.left,fun hit => ⟨hit,rfl⟩⟩

def Stopped (ops : Ops S) (h : Objects.Heap S) (xs : List Action) (tr : Objects.ArrayEdit.Trace S) :=
  ∃ pre action rest live, xs = pre ++ action :: rest ∧ tr.actions = pre ++ [action] ∧
    Walk ops h pre ⟨.normal (),live,pre⟩ ∧
    VM.Trace Linear.expansion
      (VM.start (EditSchedule.action (ArrayMethods.edit ops) action) live)
      (VM.start (.done tr.result) tr.heap) ∧
    ∀ suffix, Walk ops h (pre ++ action :: suffix) tr

theorem stopped {xs tr} (run : Walk ops h xs tr) (bad : tr.result ≠ .normal ()) :
    Stopped ops h xs tr := by
  have hooks := ArrayMethods.edit_ok (sys := Linear.machine) ops
  obtain ⟨pre,a,rest,live,order,actions,before,fail⟩ :=
    EditSchedule.committed hooks (VM.execution_iff.mp run) bad
  refine ⟨pre,a,rest,live,order,actions,VM.execution_iff.mpr before,VM.execution_iff.mpr fail,?_⟩
  intro suffix
  have all := EditSchedule.failure hooks before fail bad suffix
  rw [← actions] at all
  exact VM.execution_iff.mpr all

def Prepared (ops : Ops S) (h : Objects.Heap S) (r : Objects.ArrayUpdate.Request)
    (p : Objects.Completion Objects.ArrayUpdate.Plan) (t : Objects.Heap S) :=
  VM.Trace Linear.expansion
    (VM.start (EditSchedule.plan (ArrayMethods.edit ops) r) h)
    (VM.start (.done p) t)

theorem prepared_iff {p} : Prepared ops h r p t ↔
    Objects.ArrayUpdate.prepare ops h r = some (p,t) :=
  Effect.Implements.trace (EditSchedule.plan_iff (ArrayMethods.edit_ok _) _)

theorem failure (ok : Exact ops h r (.typeError,t) n) (nonempty : n ≠ 0) :
    ∃ p initial log, Prepared ops h r (.normal p) initial ∧ p.script.length = n ∧
      Walk ops initial p.script ⟨.typeError,t,log⟩ ∧
      Stopped ops initial p.script ⟨.typeError,t,log⟩ := by
  have exec := exact_iff.mp ok
  generalize eq : (Objects.Completion.typeError,t) = final at exec
  cases exec with
  | typeError | thrown => exact False.elim (nonempty rfl)
  | @ready initial p tr prep steps =>
    obtain ⟨result,finish,log⟩ := tr
    cases result with
    | normal | throwValue => cases eq
    | typeError =>
      cases eq
      have walk := walk_iff.mpr steps
      exact ⟨p,initial,log,prepared_iff.mpr prep,rfl,walk,stopped walk (fun bad => nomatch bad)⟩

end JsProof.JSCert.Registered.UpdateTrace
