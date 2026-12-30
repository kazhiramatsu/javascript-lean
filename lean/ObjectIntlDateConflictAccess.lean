import ObjectIntlDateConflictFields
import ObjectIntlOptionRange
import ObjectIntlDigitsLiteral

/-!
Ordinary literals and computed-property pairs insert the same two distinct keys in opposite orders. Show that each yields both original values, no other option, and the complete ordered sequence of Get operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateConflict
open Options (field)
open Digits.Access (literal peek Entries Walk)

open Values (Text Number)
open Options (ascii)
open Constraint (Column Rule)

def txt (s : Text) := Value.primitive (.text s)
def Input.value : Input → Value
  | .string s => txt s
  | .number n => .primitive (.number (.ofNat n))

def allowed : Rule → Input → Bool
  | .oneOf options,.string s => Strings.allowed s && LocaleOptions.listed options s
  | .between lo hi,.number n =>
      decide (n ≤ ArraySearch.limit) && Constraint.within lo hi (.ofNat n)
  | _,_ => false

inductive Converted : Rule → Value → Prop where
  | option {s : Text} :
      (∀ h, Strings.Coerced Options.Range.ops h (txt s) .string
        Options.Range.codec.asText (.normal s,h)) →
      (∃ option ∈ choices, ascii option = s) → Converted (.oneOf choices) (txt s)
  | count {n : Nat} : Digits.Access.ToNumber v (some (.ofNat n)) →
      Constraint.Bounded lo hi (.ofNat n) → Digits.rounded (.ofNat n) = n →
      Converted (.between lo hi) v

theorem converted {r x} (ok : allowed r x = true) : Converted r x.value := by
  cases r <;> cases x <;> try cases ok
  · rw [allowed,Bool.and_eq_true] at ok
    refine .option (fun _ => Options.Range.direct ?_) (LocaleOptions.listed_iff.mp ok.2)
    change (if Strings.allowed _ then some (Completion.normal _) else none) = _
    rw [ok.1];rfl
  · rw [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .count (Digits.Access.number rfl) (Constraint.within_iff.mp ok.2) (Digits.integer ok.1)


def Row.bag (x : Row) (computed : Bool) : Entries :=
  let a := (x.key.name,x.value.value)
  let b := (x.style.name,txt x.choice)
  if computed then [a,b] else [b,a]

def realm (bag : Entries) : Heap Unit := ⟨[{},literal bag],()⟩

theorem separate (f : Field) (s : Style) : field f.name ≠ field s.name := by
  cases f <;> cases s <;> exact of_decide_eq_true rfl

structure Contents (o : Object) (k : String) (v : Value) (l : String) (u : Value) : Prop where
  first : peek o k = v
  second : peek o l = u
  absent : ∀ t, field t ≠ field k → field t ≠ field l → peek o t = .undef

theorem pair {k l} (distinct : field k ≠ field l) (v u) :
    Contents (literal [(k,v),(l,u)]) k v l u := by
  let start : Object := {prototype:=some 0}
  change Contents ((start.put (field k) (.fresh v)).put (field l) (.fresh u)) k v l u
  refine ⟨?_,?_,?_⟩
  · rw [peek,Object.own_put_other _ distinct,Object.own_put];rfl
  · rw [peek,Object.own_put];rfl
  · intro t nk nl
    rw [peek,Object.own_put_other _ nl,Object.own_put_other _ nk];rfl

def ContentsOf (x : Row) (computed : Bool) :=
  Contents (literal (x.bag computed)) x.key.name x.value.value x.style.name (txt x.choice)

theorem contents (x : Row) (computed : Bool) : ContentsOf x computed := by
  cases computed with
  | true => exact pair (separate x.key x.style) _ _
  | false =>
    have result := pair (Ne.symm (separate x.key x.style)) (txt x.choice) x.value.value
    exact ⟨result.second,result.first,fun t nk nl => result.absent t nl nk⟩

def Read (x : Row) (computed : Bool) :=
  ∀ call, Walk call (realm (x.bag computed)) 1 (literal (x.bag computed)) (Options.names .dateTime)

theorem read (x : Row) (computed) : Read x computed :=
  fun _ => Digits.Access.walk _ rfl rfl (Digits.Access.plain _) _

end JsProof.Objects.Intl.DateConflict
