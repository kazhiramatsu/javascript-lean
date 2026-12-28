import Test262IteratorScopeWrite

/-!
The executable checker uses a compact deletion history. A successful
run constructs an actual sequence of property operations on heaps and
leaves an exact account of every string property in the last heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (Probe Helpers World ascii)
open KeyedTable.Read (Reader take text word datum)
open IteratorPlan (staticRead static_get)
open IteratorProps.Read (flags boolean)
open IteratorFrom.Read (close)
open IteratorStream.Read (checkStart)
open Assign (lengthKey)
open Iteration
open IteratorMembers (start scope listId scopeKey protoId)

def check : History → List Check → Option History
  | previous,[] => some previous
  | previous,c::cs => do
    guard (c.accept previous)
    check (c.name::previous) cs

inductive Series : Store → List Check → Store → Prop where
  | done : Series h [] h
  | step : Slot h t c → Series t cs u → Series h (c::cs) u

variable {h : Store} {o : Object} {past final : History} {cs : List Check}

theorem executed (cur : Current h past o) (ok : check past cs = some final) :
    ∃ t next, Series h cs t ∧ Current t final next := by
  induction cs generalizing h o past with
  | nil => cases ok;exact ⟨_,_,.done,cur⟩
  | cons c cs ih =>
    obtain ⟨_,valid,rest⟩ := unpack ok
    obtain ⟨_,_,step,next⟩ := written cur (guarded valid)
    obtain ⟨_,_,trace,last⟩ := ih next rest
    exact ⟨_,_,.step step trace,last⟩

theorem checked_absent {x k : Text} :
    remaining (x::past) k = none ↔ k = x ∨ remaining past k = none := by
  rw [remaining]
  by_cases same : k = x
  · rw [ite_eq_left same]
    exact ⟨fun _ => .inl same,fun _ => rfl⟩
  · rw [ite_eq_right same]
    exact ⟨fun h => .inr h,fun h => h.resolve_left same⟩

theorem no_repeats {c : Check} :
    check past (c::c::cs) = none := by
  unfold check
  by_cases hit : c.accept past = true
  · rw [hit]
    change check (c.name::past) (c::cs) = none
    have missing : c.accept (c.name::past) = false := by
      rw [Check.accept,remaining,ite_eq_left rfl];rfl
    rw [check,missing]
    rfl
  · rw [Bool.eq_false_iff.mpr hit];rfl

theorem with_missing (past : History) : remaining past (ascii "with") = none := by
  induction past with
  | nil => exact IteratorMembers.scope_holder.2.2.2
  | cons x past ih => exact checked_absent.mpr (.inr ih)
end JsProof.Test262.IteratorScope
