import JModelAsyncWaitChecks
import Test262ComputedNumeric

/-!
Run every numeric definition against the previous own property table.
Reads re-evaluate their property names without mutating that table.
An accepted spelling must cover every shortest decimal alternative.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ComputedKeys
open Test262 Test262.ComputedNumeric
open Objects (Object)
open Flow.Linear (Code machine fetch insist)
open AsyncWaitInput (fetch_iff guard_iff)
variable {s t : Object} {e : Entry} {es : List Entry} {p : Probe} {ps : List Probe}

def put (e : Entry) : Code Object Unit :=
  fetch e.name.key fun key =>
    .read fun o => .write (o.put (.string key) (data e.value)) (.done ())

theorem put_iff : Flow.Runs machine (put e) s () t ↔
    ∃ k, e.name.key = some k ∧ (∀ x, e.name.Allowed x ↔ x = k) ∧
      s.put (.string k) (data e.value) = t := by
  rw [put,fetch_iff]
  refine exists_congr fun k => ?_
  rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff]
  exact ⟨fun ⟨h,_,q⟩ => ⟨h,Numeric.all_spellings h,q⟩,
    fun ⟨h,_,q⟩ => ⟨h,rfl,q⟩⟩

theorem writes : Flow.Runs machine (Flow.Series.compile put es) s () t ↔
    Installed s es t := by
  induction es generalizing s with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun h => h ▸ .done, fun h => by cases h; rfl⟩
  | cons e es ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨u,one,more⟩
      obtain ⟨k,computed,unique,rfl⟩ := put_iff.mp one
      exact .step computed unique (ih.mp more)
    · intro h
      cases h with
      | step key unique more => exact ⟨_,put_iff.mpr ⟨_,key,unique,rfl⟩,ih.mpr more⟩

theorem alternative (done : Flow.Runs machine (Flow.Series.compile put es) s () t)
    (other : Object) : MayInstall s es other ↔ other = t :=
  (writes.mp done).all other

def inspect (p : Probe) : Code Object Unit :=
  fetch p.name.key fun key => .read fun o =>
    insist (decide (o.own (.string key) = some (data p.expected))) (.done ())

theorem inspect_iff : Flow.Runs machine (inspect p) s () t ↔ Observed s p ∧ s = t := by
  rw [inspect,fetch_iff]
  constructor
  · rintro ⟨k,name,h⟩
    obtain ⟨read,done⟩ := guard_iff.mp (Flow.Runs.read_iff.mp h)
    exact ⟨⟨k,name,Access.all_spellings name,of_decide_eq_true read⟩,
      (Flow.Runs.done_iff.mp done).2⟩
  · rintro ⟨⟨k,name,_,read⟩,rfl⟩
    exact ⟨k,name,Flow.Runs.read_iff.mpr (guard_iff.mpr ⟨decide_eq_true read,.done⟩)⟩

theorem reads : Flow.Runs machine (Flow.Series.compile inspect ps) s () t ↔
    (∀ a ∈ ps, Observed s a) ∧ s = t :=
  AsyncWaitChecks.every (fun _ _ => inspect_iff)

end JsProof.JSCert.Registered.ComputedKeys
