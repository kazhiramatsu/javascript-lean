import Test262IntlTemporalLimitRead
import Test262IntlTemporalLimitObserve
import Test262IntlTemporalLimitBind

/-!
The assertions follow the precise declarations and per-calendar order.
Separately establish that a hypothetical instant range check would stop
at the first lower-bound date. That check is absent on a plain path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalLimit
open Values (Text Number)
open Objects


open Intl.TemporalLimit
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open Intl.NumberSpan (Item)

def options (c : Calendar) : Intl.Digits.Access.Entries :=
  [("calendar",Intl.DateConflict.txt c.id)]

inductive Steps (m : Form) (out : Output) : List Step → List Expect → Prop
  | done : Steps m out [] []
  | step : Evaluated m (checkResult m out k) x →
      Steps m out ks xs → Steps m out (k::ks) (x::xs)

theorem performed {c m out} (data : Layouts c (Form.range m) out) (ks : List Step)
    (allow : ∀ k ∈ ks, Requested k) : Steps m out ks (ks.map (required m)) := by
  induction ks with
  | nil => exact .done
  | cons k ks ih =>
    exact .step (both k (allow k (.head _)) (data ..))
      (ih fun t h => allow t (.tail _ h))

structure Iteration (p : Program) (c : Calendar) : Prop where
  properties : Intl.DateAccess.Visited (options c)
  formatter : ∀ proto fn state, Intl.DateAccess.Received proto fn state
  defaults : ∀ s : Shape, Intl.DatePlain.get s.shape false ⟨[],none⟩ =
    some (Intl.DatePlain.plain s.shape)
  constructs : ∀ s, Pair (some c) s
  attainable : ∃ out, Layouts c p.form.range out
  runs : ∀ out, Layouts c p.form.range out → Steps p.form out (wanted p.form) p.observed

theorem iteration {p} (ok : verify p = true) (c) : Iteration p c := by
  rw [verify,decide_eq_true_eq] at ok
  refine ⟨Intl.DateAccess.visited _,Intl.DateAccess.received,?_,combined (some c),
    ⟨_,layouts _ _⟩,?_⟩
  · intro s;cases s <;> rfl
  · intro out data
    rw [ok]
    exact performed data _ fun _ => requested

inductive Loop (p : Program) : List Calendar → Prop
  | done : Loop p []
  | next : Iteration p c → Loop p cs → Loop p (c::cs)

-- A possible reason for the observed error. Even starting the lower
-- date at midnight or noon makes it fall outside the instant interval.
-- This does not infer which calculation an implementation performs.
structure Lower : Prop where
  acceptable : Unclipped .date false
  intended : ns .date false = -Temporal.limit - Temporal.nsPerDay / 2
  midnight : Temporal.validInstant ((civil .date false).utc {}) = false
  noon : Temporal.validInstant (ns .date false) = false
  separate : Temporal.validInstant ((civil .date true).utc {}) = true ∧
    Temporal.validInstant (ns .date true) = false

theorem lower : Lower :=
  ⟨unclipped ..,by kernel_rfl,by kernel_rfl,by kernel_rfl,by decide +kernel⟩

structure Passed (p : Program) : Prop where
  standard : Loop p calendars
  exactLimit : ns .dateTime false = -Temporal.limit - Temporal.nsPerDay + 1 ∧
    ns .dateTime true = Temporal.limit + Temporal.nsPerDay - 1
  first : Lower ∧ (∃ rest, wanted p.form = ⟨.date,false,.year⟩ :: rest)
  count : p.observed.length = if p.form.range && !p.form.parts then 14 else 16

theorem verified {p} (ok : verify p = true) : Passed p := by
  refine ⟨.next (iteration ok .iso) (.next (iteration ok .gregorian) .done),
    ⟨precise.1,precise.2.1⟩,⟨lower,?_⟩,?_⟩
  · cases form : p.form with
    | mk r m => cases r <;> cases m <;> exact ⟨_,rfl⟩
  · rw [verify,decide_eq_true_eq] at ok
    rw [ok,List.length_map]
    exact count _

end JsProof.Test262.IntlTemporalLimit
