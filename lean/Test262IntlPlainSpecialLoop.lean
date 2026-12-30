import Test262IntlPlainSpecialValue
import Test262IntlPlainSpecialLex
import ObjectArrayForInWalk

/-!
Populate the dense input list, apply the ordinary for-in cursor and
prove each assertion for every read. Fresh array and object prototypes
supply no additional enumerable property in this projection. The log
counter observes calls even in the assertion's diagnostic expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPlainSpecial
open Values Objects


open Intl.PlainSpecial
open Arrays (maxLength)
open Arrays.DenseForIn (Executed enumerated)


def Table.data (b : Table) : List Objects.Value := [.undef,.primitive .null,.primitive (.flag true),
    .primitive (.text b.simple),.object 1]

def Table.message (b : Table) (d : Datum) : Bool :=
  match codec.asText (.primitive d) with
  | some (.normal t) => Strings.allowed (b.beginning ++ t ++ b.ending)
  | _ => false

def Table.checkRow (b : Table) (v : Objects.Value) :=
  let d := match v with
    | .primitive d => d
    | _ => Datum.text b.method
  (match v with
    | .object i => decide (i = 1)
    | .primitive _ => true
    | .symbol _ => false) && checkDatum d && b.message d

def Table.check (b : Table) := b.data.all b.checkRow

def vCost : Objects.Value → Nat
  | .object _ => 1
  | _ => 0

structure Row (b : Table) (v : Objects.Value) (k : Nat) : Prop where
  executed : ∃ d n out,
    Strings.Coerced (ops b.method) (start k) v .number codec.asNumber
      (.normal n,start (k+vCost v)) ∧
    Produced n out ∧
    Conversion.Exotic.Converts (body b.method) 0 (start (k+vCost v)) (some .number) v
      (.normal (.primitive d),start (k+vCost v+vCost v)) ∧
    Direct d n out ∧
    Conversion.Exotic.Converts (body b.method) 0 (start (k+vCost v+vCost v)) none v
      (.normal (.primitive d),start (k+vCost v+vCost v+vCost v)) ∧
    ∃ label, codec.asText (.primitive d) = some (.normal label) ∧
      Text.Representable (b.beginning ++ label ++ b.ending)

theorem message {b : Table} {d} (ok : b.message d = true) :
    ∃ label, codec.asText (.primitive d) = some (.normal label) ∧
      Text.Representable (b.beginning ++ label ++ b.ending) := by
  unfold Table.message at ok
  split at ok
  next s h => exact ⟨s,h,Strings.allowed_iff.mp ok⟩
  next => cases ok

theorem checked {b : Table} {v} (ok : b.checkRow v = true) (k : Nat) : Row b v k := by
  cases v with
  | symbol i => contradiction
  | primitive d =>
    obtain ⟨⟨_,result⟩,label⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    obtain ⟨n,out,plus,ref,got⟩ := compared result
    exact ⟨d,n,out,.value (x:=.primitive d) rfl plus,ref,rfl,got,rfl,message label⟩
  | object i =>
    obtain ⟨⟨shape,result⟩,label⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    have eq : i = 1 := of_decide_eq_true shape
    cases eq
    obtain ⟨n,out,plus,ref,got⟩ := compared result
    have calls := three b.method k
    exact ⟨.text b.method,n,out,.value calls.plus plus,ref,calls.direct,got,calls.diagnostic,message label⟩

def Table.Passed (b : Table) :=
  Initialized ∧ Executed (fun v => ∀ k, Row b v k) b.data ∧
  (∀ v ∈ b.data, ∀ k, Row b v k) ∧ ∀ k, Intl.PlainSpecial.Converts b.method k

theorem loop {b : Table} (ok : b.check = true) : b.Passed := by
  have each : ∀ v ∈ b.data, ∀ k, Row b v k :=
    fun v mem k => checked ((checked_all b.checkRow b.data).mp ok v mem) k
  have small : b.data.length ≤ maxLength := by change 5 ≤ 4294967295;decide
  exact ⟨initialized,enumerated small each,each,three b.method⟩

end JsProof.Test262.IntlPlainSpecial
