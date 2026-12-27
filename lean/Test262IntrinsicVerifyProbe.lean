import Test262IntrinsicVerifyObserve

/-!
The pinned propertyHelper.js first checks attributes, then attempts
a write, compares its readback, restores after a successful write and
finally attempts deletion. No restore option is admitted. Record whether
the final state retains the original data descriptor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicVerify
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Properties (Probed)
open Constants (FrozenProbe)
variable {S : Type}

def ProbedAt (r : Layout S) (s : Site) (call : Calls S) (after : Heap S) : Prop :=
  if s.configurable then
    Probed call r.heap r.holder r.attr (s.slot.raw r.value) s.slot.trial s.writable after
  else
    FrozenProbe call r.heap r.holder r.attr (s.slot.raw r.value) s.slot.trial ∧ after = r.heap

def Finished (r : Layout S) (s : Site) (after : Heap S) : Prop :=
  if s.configurable then
    ∃ o, after.node r.holder = some o ∧ o.own r.attr = none
  else after = r.heap ∧ IntrinsicOwn.HasSlot after r.holder r.attr (s.descriptor r.value)

variable {r : Layout S} {p : Program} {s : Site} {call : Calls S} {t u : Heap S}

theorem fixed_write (no : s.configurable = false) : s.writable = false := by
  rw [Site.configurable] at no
  rw [Site.writable]
  cases loc : s.slot with
  | direct => rw [loc] at no; exact no
  | _ => rfl

theorem different (ok : Approved p s) (ready : Prepared r p s) :
    s.slot.raw r.value ≠ s.slot.trial := by
  have safe := ok.safe
  cases slot : s.slot with
  | direct => exact ready.value.distinct
  | name m =>
    rw [slot,Slot.safe] at safe
    exact Properties.Site.distinct ⟨m,.name⟩ 0 (of_decide_eq_true (Bool.and_eq_true_iff.mp safe).2)
  | length m =>
    rw [slot,Slot.safe] at safe
    exact Properties.Site.distinct ⟨m,.length⟩ 0 (of_decide_eq_true (Bool.and_eq_true_iff.mp safe).2)

theorem probe (ok : Approved p s) (ready : Prepared r p s) (call : Calls S) :
    ∃ t, ProbedAt r s call t := by
  obtain ⟨o,node,own⟩ := ready.entry
  rw [Site.descriptor] at own
  cases cfg : s.configurable with
  | false =>
    rw [cfg,fixed_write cfg] at own
    refine ⟨r.heap,?_⟩
    rw [ProbedAt,cfg]
    exact ⟨Constants.frozen_probe call node own (different ok ready),rfl⟩
  | true =>
    rw [cfg] at own
    obtain ⟨t,step⟩ := Properties.probed call node own (different ok ready)
    exact ⟨t,by rw [ProbedAt,cfg];exact step⟩

theorem ProbedAt.finished (ready : Prepared r p s) (run : ProbedAt r s call t) :
    Finished r s t := by
  rw [Finished]
  rw [ProbedAt] at run
  split at run
  next yes => rw [ite_eq_left yes]; exact run.absent
  next no => rw [ite_eq_right no]; exact ⟨run.2,run.2.symm ▸ ready.entry⟩

theorem ProbedAt.deterministic (a : ProbedAt r s call t) (b : ProbedAt r s call u) :
    t = u := by
  rw [ProbedAt] at a b
  split at a
  next yes => rw [ite_eq_left yes] at b; exact a.deterministic b
  next no => rw [ite_eq_right no] at b; exact a.2.trans b.2.symm
end JsProof.Test262.IntrinsicVerify
