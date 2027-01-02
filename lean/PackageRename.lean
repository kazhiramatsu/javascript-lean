import PackageRenameCheck
import PackageRenameExec

/-!
The public theorems take a closed comparison of both programs and the two
lookups selecting an entry. Each of these four premises is computational.
No assertion about the bundle's public API, parser or own contracts follows
from renaming. For a source contract, `verified` uses the original pre- and
postconditions even when the bundle carries unrelated contract metadata.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.PackageRename

variable {names : Table} {p q : Program} {x y : String} {f g : Function}
  {tr tr' : History} {call : Invocation}

theorem Calls.original (record : Calls names tr tr') (used : call ∈ tr') :
    ∃ name, names.lookup name = some call.name ∧ Invocation.mk name call.args ∈ tr := by
  induction record with
  | nil => cases used
  | cons row _ ih =>
    rcases List.mem_cons.mp used with here | tail
    · subst call
      exact ⟨_, row, .head _⟩
    · obtain ⟨name, same, member⟩ := ih tail
      exact ⟨name, same, .tail _ member⟩

/-- A source contract on internal calls transfers to every reachable bundle
prefix, with calls translated back into source names. -/
def RespectOriginal (names : Table) (p q : Program) (entry : State) : Prop :=
  ∀ t, Path q entry t → ∀ call ∈ t.history,
    ∃ name, names.lookup name = some call.name ∧ Allowed p ⟨name,call.args⟩

theorem respect (link : Links names p q) (fn : Functions names f g)
    (args : Args) (allowed : CallsRespect p (start f args)) :
    RespectOriginal names p q (start g args) := by
  intro t moves call used
  obtain ⟨s, source, same⟩ := path_back link (begun fn args) moves
  rw [same.histories] at used
  have prior := record_path link (begun fn args) .nil source
  obtain ⟨name, row, mem⟩ := prior.original used
  exact ⟨name, row, allowed s source _ mem⟩

section
variable (ok : check names p q = true) (row : names.lookup x = some y)
  (left : lookup p x = some f) (right : lookup q y = some g)
include ok row left right

/-- Every input, every completion, including RangeError. This equivalence
does not require either contract to admit the arguments. -/
theorem completion_iff (args : Args) (out : Completion) :
    (∃ tr, Exec p (start f args) out tr) ↔ ∃ tr, Exec q (start g args) out tr :=
  let link : Links names p q := (checked ok).links
  completions link (begun (link.entry row left right) args) out

theorem execution_iff (args : Args) (out : Completion) (calls : History) :
    Exec q (start g args) out calls ↔
      ∃ h, Exec p (start f args) out h ∧ Calls names h calls :=
  let link : Links names p q := (checked ok).links
  executions link (link.entry row left right) args out calls

theorem run_eq (args : Args) (fuel : Nat) :
    run q fuel (start g args) = attempt names (run p fuel (start f args)) :=
  let link : Links names p q := (checked ok).links
  budgets link (begun (link.entry row left right) args) fuel

theorem agree {args : Args} {c d : Completion}
    (source : Exec p (start f args) c tr) (bundle : Exec q (start g args) d tr') :
    c = d ∧ Calls names tr tr' := by
  obtain ⟨_, other, calls⟩ := (execution_iff ok row left right args d tr').mp bundle
  obtain ⟨rfl, rfl⟩ := deterministic source other
  exact ⟨rfl, calls⟩

/-- Retain the original contract and prove a matching execution in the
bundle. The caller selects an entry separately from export metadata. -/
theorem verified (proof : Valid p f) {args : Args} (admitted : Admits f args) :
    RespectOriginal names p q (start g args) ∧
    ∃ out original bundled, expected f args = some out ∧
      Exec p (start f args) out original ∧ Exec q (start g args) out bundled ∧
      Calls names original bundled ∧
      ∀ (W : Type) (host : Host W) (w : W),
        Reach q host (start g args) w (.resume out [] bundled) w [] := by
  obtain ⟨allowed, out, calls, post, source, _⟩ := proof.2 args admitted
  have link : Links names p q := (checked ok).links
  have fn := link.entry row left right
  have bundle := exec link (begun fn args) source
  exact ⟨respect link fn args allowed, out, calls, _, post, source, bundle,
    recorded link fn source, fun _ => reproduce bundle⟩
end

end JsProof.PackageRename
