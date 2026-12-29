import ObjectArrayJoinDense
import Test262TypedJoinFormatRead

/-!
Number.prototype.toString() and ToString on Number both select
Number::toString at radix ten. The same admissible decimal formatter
is used for each invocation in this profile. This is a stated
stability condition in addition to ECMA-262 (2025) §6.1.6.1.20.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinFormat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take number Reader)
open TypedJoin (Separator argument convert initial)
open TypedCallback.Read (binding)
open Assignments (ascii)
open TypedWindow (Memory Event)
open ArrayJoin (item)
open TypedArrayIndex (Snapshot)
open TypedJoin (strings codec)

structure Format where
  format : Number → Text
  valid : ∀ n, Strings.allowed (format n) = true
  short : ∀ n, (format n).length ≤ 128
  zero : format (.ofNat 0) = [48]
  one : format (.ofNat 1) = [49]

def words (r : Format) (ns : List Number) := ns.map r.format

def asText (s : Text) : V := .primitive (.text s)
def arrayId := 9

def showValue (r : Format) (d : Separator) (h : Memory) : V → Option (Outcome (List Event) Text)
  | .primitive (.number n) => some (.normal (r.format n),h)
  | v => Strings.toText (strings (convert d)) h v

def byArray (r : Format) (d : Separator) (xs : List Text) : ArrayJoin.Ops (List Event) :=
  ⟨ArrayJoin.Dense.base (ArrayJoin.Dense.array asText xs) arrayId,showValue r d⟩

def byTyped (r : Format) (d : Separator) (a : Snapshot) : ArrayJoin.Ops (List Event) :=
  ⟨TypedJoin.base a,showValue r d⟩

def divide (d : Separator) (h : Memory) : Option (Outcome (List Event) Text) :=
  match argument d with
  | .primitive .undef => some (.normal [44],h)
  | v => Strings.toText (strings (convert d)) h v

def supported : Separator → Bool
  | .primitive (.number n) => decide (n = .ofNat 0 ∨ n = .ofNat 1)
  | .primitive (.big _) | .symbol | .throwing => false
  | _ => true

variable {r : Format} {d : Separator} {ns : List Number} {i : Nat} {s : Text}

theorem number_divide (n : Number) (h : Memory) :
    divide (.primitive (.number n)) h =
      (codec.asText (.primitive (.number n))).map (fun val => (val,h)) := rfl

theorem delimiter (r : Format) (ok : supported d = true) (h : Memory)
    (ops : ArraySearch.Ops (List Event)) :
    ArrayJoin.delimiter ⟨ops,showValue r d⟩ h (argument d) = divide d h := by
  cases d with
  | primitive v =>
    cases v with
    | number n =>
      cases of_decide_eq_true ok with
      | inl z =>
        subst n
        change some (Objects.Completion.normal (r.format (.ofNat 0)),h) = _
        have got : codec.asText (.primitive (.number (.ofNat 0))) = some (.normal [48]) := by kernel_rfl
        rw [r.zero,number_divide,got];rfl
      | inr one =>
        subst n
        change some (Objects.Completion.normal (r.format (.ofNat 1)),h) = _
        have got : codec.asText (.primitive (.number (.ofNat 1))) = some (.normal [49]) := by kernel_rfl
        rw [r.one,number_divide,got];rfl
    | _ => rfl
  | _ => rfl

theorem formatted (hit : item (words r ns) i = some s) :
    ∃ n, atIndex (ns.map Datum.number) i = some (.number n) ∧ s = r.format n := by
  induction ns generalizing i with
  | nil => cases hit
  | cons n ns ih =>
    cases i with
    | zero => cases hit;exact ⟨n,rfl,rfl⟩
    | succ j => exact ih hit

theorem text_element (r : Format) (d : Separator) (h : Memory) (xs : List Text)
    (ok : Strings.allowed s = true) :
    ArrayJoin.element (byArray r d xs) h (asText s) = some (.normal s,h) := by
  have known : codec.asText (asText s) = some (.normal s) := by
    change (if Strings.allowed s then some (Objects.Completion.normal s) else none) = _
    rw [ok];rfl
  change (codec.asText (asText s)).map (fun value => (value,h)) = _
  rw [known]
  rfl
end JsProof.Test262.TypedJoinFormat
