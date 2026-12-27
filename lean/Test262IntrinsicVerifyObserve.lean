import Test262IntrinsicVerifyLayout

/-!
Read the same primary slot for each assertion, any descriptor value
expression, and the helper call. The result of a TypeError assertion is
not supplied by a user callback. Both attempts are rejected before entry.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicVerify
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntrinsicOwn (Reads HasSlot)

variable {S : Type}

def Extra.Observes (r : Layout S) (src : Target) : Extra → Prop
  | .none => True
  | .repeatType expected => r.Read src ∧ IntrinsicType.typeOf r.caps.callable r.value = expected
  | .readName expected =>
    r.Read src ∧ r.value = .object r.holder ∧ Reads r.heap r.holder (key "name") expected
  | .attempts => (r.Read src ∧ Rejected r .invoke) ∧ (r.Read src ∧ Rejected r .construct)

def Expected.Observes (r : Layout S) (src : Target) (old : V) : Expected → Prop
  | .absent => True
  | .self => r.Read src ∧ r.value = old ∧ Reads r.heap r.holder r.attr old
  | .literal expected => expected = old ∧ Reads r.heap r.holder r.attr expected

structure Observed (r : Layout S) (p : Program) (s : Site) : Prop where
  reference : r.Read p.target
  typeOf : IntrinsicType.typeOf r.caps.callable r.value = p.expected
  next : p.extra.Observes r p.target
  descriptor : HasSlot r.heap r.holder r.attr
    (.data (s.slot.raw r.value) p.fields.writable p.fields.enumerable p.fields.configurable)
  old : p.fields.value.Observes r p.target (s.slot.raw r.value)

variable {p : Program} {s : Site} {r : Layout S}

theorem Prepared.previous (ready : Prepared r p s) :
    Reads r.heap r.holder r.attr (s.slot.raw r.value) := ready.entry.read

theorem Prepared.additional (ready : Prepared r p s) (ok : Approved p s) :
    p.extra.Observes r p.target := by
  have next := ok.next
  cases test : p.extra with
  | none => trivial
  | repeatType v =>
    rw [test,Extra.matches] at next
    exact ⟨ready.read,ready.value.type.trans (of_decide_eq_true next)⟩
  | readName v =>
    have read := ready.previous
    have location := ready.choose
    rw [test,Extra.matches] at next
    cases pos : s.slot with
    | name m =>
      rw [pos] at next read location
      have eq : (Slot.name m).raw r.value = v := of_decide_eq_true next
      rw [eq] at read
      change r.value = .object r.holder ∧ r.attr = key "name" at location
      rw [location.2] at read
      exact ⟨ready.read,location.1,read⟩
    | _ => rw [pos] at next; cases next
  | attempts =>
    rw [test,Extra.matches] at next
    have shape := ready.value
    cases tag : s.tag with
    | object =>
      rw [tag] at shape
      have refused := reject_attempts shape
      exact ⟨⟨ready.read,refused.1⟩,ready.read,refused.2⟩
    | _ => rw [tag] at next; cases next

theorem Prepared.expected (ready : Prepared r p s) (ok : Approved p s) :
    p.fields.value.Observes r p.target (s.slot.raw r.value) := by
  have value := ok.old
  cases kind : p.fields.value with
  | absent => trivial
  | self =>
    rw [kind,Expected.matches] at value
    refine ⟨ready.read,?_,ready.previous⟩
    cases loc : s.slot with
    | direct => rfl
    | _ => rw [loc] at value; cases value
  | literal v =>
    rw [kind,Expected.matches] at value
    have eq : v = s.slot.raw r.value := by
      cases loc : s.slot with
      | direct => rw [loc] at value; cases value
      | _ => rw [loc] at value; exact of_decide_eq_true value
    rw [eq]
    exact ⟨rfl,ready.previous⟩

theorem Prepared.observed (ready : Prepared r p s) (ok : Approved p s) : Observed r p s := by
  refine ⟨ready.read,ready.value.type.trans ok.answer,ready.additional ok,?_,ready.expected ok⟩
  rw [ok.writes,ok.hidden,ok.delete]
  exact ready.entry
end JsProof.Test262.IntrinsicVerify
