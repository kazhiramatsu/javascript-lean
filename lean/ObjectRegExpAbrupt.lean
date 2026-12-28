import ObjectRegExpEntry

/-! Abrupt completion at subject conversion precedes all RegExpExec
work. Last-index conversion runs after the subject, before any search
or write, including on expressions with neither g nor y. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCore
open RegExpUnit (Ops)
open Values (Text)
open Strings.Composition (text)
variable {S : Type} {ops : Ops S} {slots : Slots} {h t u : Heap S}
  {i fn : ObjectId} {arg reason : Value} {p : Code} {s : Text}

def ConversionThrow (conv : Strings.Ops S) (h : Heap S) (v reason : Value) (t : Heap S) :=
  Strings.Coerced conv h v .string conv.codec.asText (.throwValue reason,t)

theorem subject_throw (slot : slots i = some p)
    (abrupt : ConversionThrow ops.strings h arg reason t) :
    exec ops slots h (.object i) arg = some (.throwValue reason,t) :=
  (exec_iff slot).mpr (.thrown abrupt)

theorem subject_test_throw {op : RegExpExec.Ops S}
    (abrupt : ConversionThrow op.strings h arg reason t) :
    RegExpUnit.test op h (.object i) arg = some (.throwValue reason,t) :=
  RegExpUnit.test_iff.mpr (.thrown abrupt)

def IndexThrow (ops : Ops S) (h : Heap S) (i : ObjectId) (reason : Value) (t : Heap S) :=
  ∃ v u, Get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel (.normal v,u) ∧
    Strings.Coerced ops.strings u v .number ops.strings.codec.asNumber (.throwValue reason,t)

theorem index_throw (slot : slots i = some p) (valid : Text.Representable s)
    (ok : supported p s = true) (abrupt : IndexThrow ops h i reason t) :
    exec ops slots h (.object i) (text s) = some (.throwValue reason,t) := by
  obtain ⟨v,u,read,conversion⟩ := abrupt
  refine (exec_iff slot).mpr (.normal ?_ ⟨ok,.normal read (.thrown conversion)⟩)
  exact Strings.coerce_iff.mp (Strings.Composition.as_text valid ops.strings h)

theorem index_test_throw (slot : slots i = some p) (valid : Text.Representable s)
    (ok : supported p s = true) (abrupt : IndexThrow ops h i reason t)
    (lookup : RegExpExec.Read (dispatch ops slots fn) h i RegExpExec.execKey
      (.normal (.object fn),h)) :
    RegExpUnit.test (dispatch ops slots fn) h (.object i) (text s) =
      some (.throwValue reason,t) := by
  rw [test_agrees valid slot lookup,index_throw slot valid ok abrupt]
  rfl

end JsProof.Objects.RegExpCore
