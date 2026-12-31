import Test262IntlLocaleGetterOrderRealm
import ObjectEnumerateArray

/-!
Compare read schedules using the same field table and callbacks. On the earlier implementation path the absent pair of variant events is observable independently of the contents of the constructed locale, which the Script discards.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleGetterOrder
open Values Objects


open Intl.LocaleGetterOrder (Slot order earlier scan)
open Intl.Options (ascii)
abbrev Log := List Text

def events : Slot → Log
  | .field .weekday => []
  | .numeric => [ascii "get numeric"]
  | .field k => [ascii ("get " ++ k.name),ascii ("toString " ++ k.name)]

def expected (ks : List Slot) : Log := ascii "tag toString" :: ks.flatMap events

def run (ks : List Slot) := scan getter strings bag ks start

def check (ks : List Slot) (p : Log) :=
  match run ks with
  | none => false
  | some t => decide (t.extra.entries = p) && decide (t.extra.active = none) &&
      decide (p.length ≤ Arrays.maxLength)

structure Executed (ks : List Slot) (p : Log) : Prop where
  visited : ∃ t, run ks = some t ∧ Intl.LocaleGetterOrder.Trace getter strings bag ks start t ∧
    t.extra.entries = p ∧ t.extra.active = none
  dense : ∀ (f : Arrays.Factory Unit) (h : Heap Unit),
    ∃ i t, Enumerate.Created f h (p.map fun s => .primitive (.text s)) i t

theorem executed {ks p} (ok : check ks p = true) : Executed ks p := by
  unfold check at ok
  split at ok
  · contradiction
  next t hit =>
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at ok
    refine ⟨⟨_,hit,Intl.LocaleGetterOrder.traced hit,ok.1.1,ok.1.2⟩,?_⟩
    intro f h
    have small : (p.map fun s => Objects.Value.primitive (.text s)).length ≤ Arrays.maxLength := by
      rw [List.length_map]; exact ok.2
    obtain ⟨_,_,made⟩ := Enumerate.create_small f h small
    exact ⟨_,_,Enumerate.created made⟩

set_option maxHeartbeats 3200000

theorem modern : Executed order (expected order) := executed (by kernel_rfl)

theorem without_variants : Executed earlier (expected earlier) := executed (by kernel_rfl)

theorem fewer : (expected order).length = (expected earlier).length + 2 := by kernel_rfl

end JsProof.Test262.IntlLocaleGetterOrder
