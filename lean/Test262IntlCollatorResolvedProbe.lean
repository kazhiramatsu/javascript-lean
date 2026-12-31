import ObjectIntlCollatorResolved
import Test262IntlPluralPropertiesFields

/-!
Reuse the generic propertyHelper.js transition including the trial
write, restore and lasting delete. The branch for a missing optional
field models the hasOwnProperty guard and performs no write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorResolved
open Values Objects


open Intl.CollatorResolved
open Intl.Options (ascii field)
open Intl.PrototypeTaint (Default)
open IntlPluralProperties (Checked checked Requests probeLocale)
open GeneratorMeta (V)
open IntlProbeRecord (ProbeOK)

def requests (s : Defaults) (rs : List Row) : Requests :=
  rs.map fun r => (ascii r.name,r.read s)

theorem canProbe {s : Defaults} (valid : Default s.locale)
    {r : Row} {v : V} (has : r.read s = some v) : ProbeOK v DataProbe.trial := by
  cases r with
  | locale => cases has;exact probeLocale valid
  | usage | sensitivity | collation => cases has;exact ⟨rfl,by decide⟩
  | punctuation =>
    cases has
    exact ⟨rfl,fun bad => nomatch bad⟩
  | numeric =>
    rw [Row.read] at has
    cases eq : s.numeric with
    | none => rw [eq] at has;cases has
    | some b => rw [eq] at has;cases has;exact ⟨rfl,fun bad => nomatch bad⟩
  | first =>
    rw [Row.read] at has
    cases eq : s.casing with
    | none => rw [eq] at has;cases has
    | some k => rw [eq] at has;cases has;cases k <;> exact ⟨rfl,by decide⟩

theorem matchesAll {s : Defaults} (valid : Default s.locale) (rs : List Row) :
    IntlPluralProperties.Matches (record s) (requests s rs) := by
  intro k v mem
  induction rs with
  | nil => cases mem
  | cons r rs ih =>
    cases mem with
    | head => exact ⟨slot s r,fun _ h => ⟨_,canProbe valid h⟩⟩
    | tail _ hit => exact ih hit

theorem distinct (s : Defaults) : ((requests s schedule).map Prod.fst).Nodup := by
  change (schedule.map fun r => ascii r.name).Nodup
  exact Intl.ResultTable.unique (by kernel_rfl)

theorem inspected {i : ObjectId} {h : Classes.Store} {s : Defaults}
    (valid : Default s.locale) (node : h.node i = some (record s)) :
    ∃ t, Checked i h (requests s schedule) t :=
  checked node (distinct s) (matchesAll valid _)

end JsProof.Test262.IntlCollatorResolved
