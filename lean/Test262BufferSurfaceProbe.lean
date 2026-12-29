import Test262BufferBrandRealm

/-!
Trial writes, restorations and optional descriptor deletion in the pinned property helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSurface
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Test262.GeneratorMeta (World key str num flag fn hidden objectProto functionProto)
open BufferBrand (proto callee initial field)
open JsProof.Test262.GeneratorMeta (Store V poisonCall unpack repack guarded writeCheck deleteCheck)

/-- The pinned helper explicitly skips a configurable check when the
expected configurable field is undefined. Other fields are still probed. -/
def data (h : Store) (i : ObjectId) (k : Key) (v : V) (write remove : Bool) :
    Option Store := do
  let o ← h.node i
  let .data old w false true ← o.own k | none
  guard (Properties.same old v && (w == write))
  let (.normal read,t) ← Objects.get poisonCall h i k (.object i) 1 | none
  guard (Properties.same read v)
  let r ← writeCheck t i k old write
  if remove then deleteCheck r i k true else some r

inductive Final (i : ObjectId) (k : Key) (r : Store) : Bool → Store → Prop where
  | keep : Final i k r false r
  | erase : deleteCheck r i k true = some t → Final i k r true t

structure Probed (h : Store) (i : ObjectId) (k : Key) (v : V) (write remove : Bool)
    (t : Store) : Prop where
  trace : ∃ o a b, h.node i = some o ∧ o.own k = some (.data v write false true) ∧
    Get poisonCall h i k (.object i) 1 (.normal v,a) ∧ writeCheck a i k v write = some b ∧
    Final i k b remove t

theorem data_iff :
    data h i k v w remove = some t ↔ Probed h i k v w remove t := by
  constructor
  · intro ok
    rw [data] at ok
    obtain ⟨o,node,a⟩ := unpack ok
    obtain ⟨d,slot,b⟩ := unpack a
    cases d with
    | accessor => cases b
    | data old actual e c =>
      cases e <;> cases c <;> try cases b
      obtain ⟨_,info,c⟩ := unpack b
      obtain ⟨same,writable⟩ := Bool.and_eq_true _ _ |>.mp (guarded info)
      have value := (Properties.same_iff ..).mp same
      have eq : actual = w := eq_of_beq writable
      subst old actual
      obtain ⟨⟨r,next⟩,seen,c⟩ := unpack c
      cases r with
      | typeError | throwValue => cases c
      | normal x =>
        obtain ⟨_,checked,d⟩ := unpack c
        have read := (Properties.same_iff ..).mp (guarded checked)
        subst x
        obtain ⟨ready,trial,done⟩ := unpack d
        refine ⟨o,next,ready,node,slot,get_iff.mpr seen,trial,?_⟩
        cases remove with
        | false =>
          have eq : some ready = some t := done
          cases eq
          exact .keep
        | true => exact .erase done
  · rintro ⟨o,a,b,node,own,read,wrote,done⟩
    rw [data]
    apply repack node
    apply repack own
    apply repack (x := ()) _
    · apply repack (get_iff.mp read)
      apply repack (x := ()) _
      · apply repack wrote
        cases done with
        | keep => rfl
        | erase gone => exact gone
      · rw [(Properties.same_iff ..).mpr rfl]; rfl
    · rw [(Properties.same_iff ..).mpr rfl]
      cases w <;> rfl

theorem Probed.hidden (p : Probed h i k v w remove t) :
    ¬ Properties.Enumerates h i k := by
  obtain ⟨_,_,_,node,own,_⟩ := p.trace
  exact Properties.hidden node own

theorem Probed.deleted (p : Probed h i k v w true t) :
    ∃ o, t.node i = some o ∧ o.own k = none := by
  obtain ⟨_,_,_,_,_,_,_,final⟩ := p.trace
  cases final with
  | erase removed =>
    obtain ⟨_,o,_,node,missing⟩ := GeneratorMeta.deleteChecked removed
    exact ⟨o,node,Option.isNone_iff_eq_none.mp missing⟩

end JsProof.Test262.BufferSurface
