import Test262IntlDigitOptionsValues
import ObjectIntlLegacy

/-!
Digit readback is a projection of resolvedOptions. The selected
receiver must be branded even when the optional legacy clause is
enabled. All other payload slots remain unconstrained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitOptions
open Values Objects


open Intl
open Intl.Digits (Input Limits Reason Parts upper)
open Intl.Digits.Access (literal)
open Intl.Options (field)
open Intl.Locales (text)

def selected := field "maximumFractionDigits"
def payload (o : Object) (n : Nat) := o.put selected (.fresh (ArrayCallback.indexValue n))
def observed (h : GeneratorMeta.Store) (o : Object) (n : Nat) :=
  (h.allocate (payload o n)).2
def slots := Intl.register (fun _ _ => false) 14 .number

def readback (ops : Legacy.Ops Unit) (enabled : Bool) (h : GeneratorMeta.Store)
    (o : Object) (n : Nat) :=
  Legacy.method ops enabled .number slots (.object 14) [] h fun _ _ h =>
    let (i,t) := h.allocate (payload o n)
    some (.normal (.object i : Objects.Value),t)

structure Shows (h : GeneratorMeta.Store) (n : Nat) : Prop where
  projection : ∀ ops enabled o, readback ops enabled h o n =
    some (.normal (.object h.nodes.length),observed h o n)
  got : ∀ call o, Get call (observed h o n) h.nodes.length selected (.object h.nodes.length) 1
    (.normal (ArrayCallback.indexValue n),observed h o n)

theorem shows (h : GeneratorMeta.Store) (n : Nat) : Shows h n := by
  constructor
  · intro ops enabled o
    rw [readback,Legacy.method,Legacy.branded (f:=.number) rfl]
    rfl
  · exact fun _ _ => ⟨_,.own (Heap.node_allocate _ _) (Object.own_put ..),.data⟩

structure Currency (code : Text) (x : Number) (expected : Nat) : Prop where
  length : code.length = 3
  uppercase : ∀ c ∈ code, 65 ≤ c ∧ c ≤ 90
  result : ∀ n, ∃ limits, Constructed .english (money code x) (.currency n) (upper x)
    (.ok ⟨some limits,none,1,.auto⟩) ∧ limits.low ≤ limits.high ∧ limits.high = expected ∧
    Shows (before .english (money code x)) limits.high

theorem amount {code x k} (ok : Trial.valid (.amount code x k) = true) : Currency code x k := by
  rw [Trial.valid,Bool.and_eq_true,Bool.and_eq_true,Constraint.within_iff,decide_eq_true_eq,
    upperCode,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1,fun c mem => of_decide_eq_true
    ((Values.checked_all _ _).mp ok.1.1.2 c mem),?_⟩
  intro n
  have got : Digits.Access.read (literal (money code x)) = some (upper x) := by rfl
  have computed := Digits.currency ok.1.2 n
  exact ⟨_,constructed _ got computed,Nat.min_le_right _ _,ok.2,shows _ _⟩

end JsProof.Test262.IntlDigitOptions
