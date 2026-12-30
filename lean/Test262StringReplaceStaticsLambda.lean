import Test262StringReplaceStaticsStart
import ObjectStringReplaceTrace
import ObjectStringExpression
import Test262StringReplaceLibrary

/-! The closed functional replacement tests the three actual arguments.
It does not observe this or write any field. The function identity is
fresh and the temporary allocation leaves the record projection intact. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringReplaceStatics
open Objects
open Values (Text Number)
open Strings (allowed allowed_iff)
open RegExpLegacySnapshot (saved Preserved preserved)
open RegExpLegacyAccess (Convert World)
open Strings.Functional (Job)
open Strings.Replacement (positions)

structure Action where
  text : Text
  needle : Text
  index : Nat
  returned : Text
  expected : Text
  deriving Repr, Lean.ToExpr

def callbackId := 38

def staged (v : View) := (saved v).allocate {prototype := some RegExpLegacySnapshot.functionProto}

def projected (h : World Unit) := {h with nodes := h.nodes.take callbackId}

theorem projection (v : View) :
    (staged v).1 = callbackId ∧ (saved v).node callbackId = none ∧
    projected (staged v).2 = saved v := ⟨rfl,rfl,rfl⟩

def job (q : Action) : Job := ⟨.object callbackId,q.text,q.needle⟩

def ops (q : Action) : Strings.Ops (RegExpLegacyAccess.State Unit) where
  codec := StringScripts.codec
  conversion := {
    get := fun _ _ _ => none
    callable := fun _ f => decide (f = .object callbackId)
    call := fun h f r args =>
      if f = .object callbackId ∧ r = .undef ∧ args = (job q).args q.index then
        some (.normal (.primitive (.text q.returned)),h)
      else none }
  toPrimitive := Symbols.Constant.toPrimitive.id
  isRegExp := fun h _ => some (.normal false,h)

def prefixText (q : Action) := (job q).add [] 0 q.index q.returned
def inserted (q : Action) := prefixText q ++ q.text.drop (q.index + q.needle.length)

def Action.check (q : Action) :=
  decide (q.index ≤ 9007199254740991 ∧
    positions .once q.text q.needle = [q.index] ∧ inserted q = q.expected) &&
  ((allowed q.text && allowed q.needle) &&
    (allowed q.returned && (allowed (prefixText q) && allowed q.expected)))

def Arguments (q : Action) : Prop :=
  (job q).args q.index =
    [.primitive (.text q.needle),.primitive (.number (.ofNat q.index)),.primitive (.text q.text)] ∧
    (Number.ofNat q.index).finiteUnits = some (false,q.index * 2^1074)

def Replaced (q : Action) (v : View) : Prop :=
  let h := (staged v).2
  Arguments q ∧
  Strings.Functional.Executed (ops q) .once (job q) h ⟨.normal q.expected,h,[q.index]⟩ ∧
  projected h = saved v

theorem replaced {q : Action} (ok : q.check = true) (v : View) : Replaced q v := by
  unfold Action.check at ok
  obtain ⟨nums,valid⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨limit,indices,expected⟩ := of_decide_eq_true nums
  simp only [Bool.and_eq_true_iff,allowed_iff] at valid
  obtain ⟨⟨txt,needle⟩,sent,mid,want⟩ := valid
  let h := (staged v).2
  have called : (ops q).conversion.call h (job q).fn .undef ((job q).args q.index) =
      some (.normal (.primitive (.text q.returned)),h) :=
    ite_eq_left ⟨rfl,rfl,rfl⟩
  have applied := Strings.Functional.Applied.returned (i:=q.index) (ops:=ops q) (j:=job q)
    called (Strings.coerce_iff.mp (Strings.Composition.as_text sent (ops q) h))
  have selected := Strings.Replacement.correct .once q.text q.needle
  rw [indices] at selected
  refine ⟨⟨rfl,Number.natural_exact (Nat.le_trans limit (by decide))⟩,
    ⟨rfl,txt,needle,[q.index],selected,?_⟩,(projection v).2.2⟩
  rw [← expected] at want ⊢
  exact .step applied mid (.done want)

end JsProof.Test262.StringReplaceStatics
