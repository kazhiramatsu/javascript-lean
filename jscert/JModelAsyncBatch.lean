import JModelAsyncDriver

/-!
A reaction may issue several task operations before the next job.
Only the task component changes during that batch. At the VM boundary,
the enclosing caller is framed around launch, scheduling and acceptance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncBatch
open Test262 Flow.Linear AsyncMachine

variable {W S T J O : Type}

def issue (apply : T → O → Option T) (ops : List O) : Code T Unit :=
  Flow.Series.compile (fun op => AsyncMachine.modify fun t => apply t op) ops

theorem issue_iff {apply : T → O → Option T} {ops : List O} {s t : T} :
    Ends (issue apply ops) s () t ↔ ops.foldlM apply s = some t := by
  rw [issue,relation]
  exact Flow.Series.execute (fun {_ _ _} => relation.symm.trans modify_iff)

theorem append {apply : T → O → Option T} {xs ys : List O} {s t : T} :
    Ends (issue apply (xs ++ ys)) s () t ↔
      ∃ u, Ends (issue apply xs) s () u ∧ Ends (issue apply ys) u () t :=
  Flow.Series.trace_append

def install (tasks : Cell S T) (apply : T → O → Option T)
    (first : S) (ops : List O) : Code S Unit :=
  .write first (tasks.embed (issue apply ops))

theorem install_eq (tasks : Cell S T) (apply : T → O → Option T) (first : S) (ops : List O)
    (s : S) :
    effect (install tasks apply first ops) s =
      (ops.foldlM apply (tasks.get first)).map (fun t => ((),tasks.put first t)) := by
  rw [install,effect,Cell.embedded]
  have eq : effect (issue apply ops) (tasks.get first) =
      (ops.foldlM apply (tasks.get first)).map (fun t => ((),t)) := by
    cases a : effect (issue apply ops) (tasks.get first) with
    | none =>
      cases b : ops.foldlM apply (tasks.get first) with
      | none => rfl
      | some t =>
        have h := trace_iff.mp (issue_iff.mpr b)
        rw [a] at h
        cases h
    | some r =>
      obtain ⟨⟨⟩,t⟩ := r
      rw [issue_iff.mp (trace_iff.mpr a)]
      rfl
  rw [eq]
  cases ops.foldlM apply (tasks.get first) <;> rfl

def commit (tasks : Cell S T) (apply : T → O → Option T)
    (ops : List O) (finish : S → S) : Code S Unit :=
  (tasks.embed (issue apply ops)).bind fun _ =>
  .read fun current => .write (finish current) (.done ())

theorem commit_eq (tasks : Cell S T) (apply : T → O → Option T)
    (ops : List O) (finish : S → S) (s : S) :
    effect (commit tasks apply ops finish) s =
      (ops.foldlM apply (tasks.get s)).map (fun t => ((),finish (tasks.put s t))) := by
  have applied := install_eq tasks apply s ops s
  rw [install,effect] at applied
  rw [commit,sequence,applied]
  cases ops.foldlM apply (tasks.get s) <;> rfl

def Path (w : W) (m : LinearJobs.Processor S J) (init : Code S Unit)
    (accept : S → Bool) (seed s : S) (js : List J) (t : S) : Prop :=
  LinearJobs.Trace (AsyncDriver.processor m) (Cell.right.embed init)
    (fun p => accept p.2) (w,seed) (w,s) js (w,t)

theorem path_iff {w : W} {m : LinearJobs.Processor S J} {init : Code S Unit}
    {accept : S → Bool} {seed s t : S} {js : List J} :
    Path w m init accept seed s js t ↔
      Ends init seed () s ∧ Reactions.Runs m.fifo s js t ∧ accept t = true := by
  rw [Path,AsyncDriver.framed,and_iff_right rfl,LinearJobs.trace_iff,relation,runs_iff]


def processor (e : Reactions.Engine S J) (handle : J → Code S Unit)
    (law : ∀ j s, effect (handle j) s = (e.handle s j).map (Prod.mk ())) :
    LinearJobs.Processor S J where
  fifo := e
  handle := handle
  job j s t := by
    rw [law]
    cases e.handle s j <;> constructor <;> intro h <;> cases h <;> rfl

theorem overwrite {w : W} {m : LinearJobs.Processor S J} {init : Code S Unit}
    {accept : S → Bool} {start : Option S} {s t : S} {js : List J}
    (launch : ∀ seed, effect init seed = start.map (Prod.mk ())) :
    (∀ seed, Path w m init accept seed s js t) ↔
      start = some s ∧ Reactions.Runs m.fifo s js t ∧ accept t = true := by
  constructor
  · intro h
    obtain ⟨started,ran,post⟩ := path_iff.mp (h s)
    rw [relation,runs_iff,launch] at started
    cases start with
    | none => cases started
    | some v => cases started; exact ⟨rfl,ran,post⟩
  · rintro ⟨begin,ran,post⟩ seed
    refine path_iff.mpr ⟨?_,ran,post⟩
    rw [relation,runs_iff,launch,begin]
    rfl

end JsProof.JSCert.Registered.AsyncBatch
