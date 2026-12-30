import ObjectIntlDateStyleGet
import ObjectIntlDateOffsetReject

/-!
The conversion occurs after the target Get and before the next option read. The complete option list is independent of the object's insertion order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateStyle
open Digits.Access (Walk peek)
open DateConflict (Input)
def Field.index : Field → Nat
  | .date => 18
  | .time => 19
  | .period => 11
  | .digits => 15
  | .zone => 16
def Field.before (k : Field) := (Options.names .dateTime).take k.index
def Field.later (k : Field) := (Options.names .dateTime).drop (k.index+1)
def Field.hint : Field → Conversion.Hint
  | .digits => .number
  | _ => .string

def finish (k : Field) (x : Source) := memory k x (calls x k.hint)

theorem order (k : Field) :
    k.before ++ k.key :: k.later = Options.names .dateTime := by cases k <;> rfl

def Activated (k : Field) (x : Source) : Option Input → Prop
  | none => finish k x = memory k x
  | some (.string t) =>
    ∀ id, Strings.toText (ops id x) (memory k x) x.value = some (.normal t,finish k x)
  | some (.number m) =>
    ∃ n, (∀ id, Strings.toNumber (ops id x) (memory k x) x.value = some (.normal n,finish k x)) ∧
      Constraint.Bounded 1 3 n ∧ Digits.rounded n = m

theorem activated {k x e} (ok : Selected k x e) : Activated k x e := by
  cases ok with
  | absent missing => cases x <;> first | rfl | cases missing
  | text _ chosen complete =>
    intro id
    have hint : k.hint = .string := by
      cases k <;> first | rfl | cases chosen
      rename_i n eq bound wrong
      rcases wrong with ⟨absent,_⟩|⟨_,num,_⟩
      · cases absent
      · cases num
    rw [finish,hint]
    exact Strings.coerce_iff.mpr (complete id)
  | count type _ complete bound integer =>
    cases type
    exact ⟨_,fun id => Strings.coerce_iff.mpr (complete id),bound,integer⟩

structure Processed (k : Field) (x : Source) (e : Option Input) : Prop where
  localeList : Canonical.collectInput Canonical.Box.ops Filter.before (DateOffset.locale true) =
    some (.normal (DateOffset.tags true),DateOffset.after true)
  oneKey : ∀ name, name ≠ Options.field k.key → (bag k x).own name = none
  splitReads : k.before ++ k.key :: k.later = Options.names .dateTime
  initial : ∀ call, Walk call (memory k x) 1 (bag k x) k.before
  active : ∀ call, Get call (memory k x) 1 (Options.field k.key) (.object 1) 2
    (.normal x.value,memory k x)
  selection : Selected k x e
  converted : Activated k x e
  final : ∀ call, Walk call (finish k x) 1 (bag k x) k.later

theorem processed {k x e} (ok : reading k x e = true) : Processed k x e := by
  refine ⟨DateOffset.collected true,?_,order k,
    fun _ => Digits.Access.walk _ rfl rfl (Digits.Access.plain _) _,?_,selected ok,activated (selected ok),
    fun _ => Digits.Access.walk _ rfl rfl (Digits.Access.plain _) _⟩
  · intro name ne
    let o : Object := {prototype:=some 0}
    exact Object.own_put_other o ne _
  · have own : (bag k x).own (Options.field k.key) = some (.fresh x.value) := Object.own_put ..
    exact fun _ => ⟨some ⟨1,.fresh x.value⟩,.own (o:=bag k x) rfl own,.data⟩

end JsProof.Objects.Intl.DateStyle
