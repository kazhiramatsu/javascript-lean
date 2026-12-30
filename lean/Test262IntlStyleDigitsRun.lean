import Test262IntlStyleDigitsRecords
import Test262IntlStyleDigitsRead

/-!
The two-call Script obtains the maximum first, creates a second result
object, and reads the minimum there. For the nested loops both reads share
one object. The induction records every occurrence in iteration order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlStyleDigits
open Values Objects


open Objects.Intl.StyleDigits
open Objects.Intl.Format (natural)
open Objects.Intl.Options (ascii)
open Scene (stage)

def singleHeap (code : Text) := stage .callEmpty (bag .omitted code)
def singleValue (d : CurrencyDigits) (code : Text) := result d .omitted code

structure Single (d : CurrencyDigits) (code : Text) : Prop where
  made : Constructed d .omitted code .callEmpty
  first : Reflected (singleValue d code) (singleHeap code)
  second : Reflected (singleValue d code) ((singleHeap code).allocate (record (singleValue d code))).2
  distinct : (singleHeap code).nodes.length ≠
    ((singleHeap code).allocate (record (singleValue d code))).2.nodes.length
  same : natural (singleValue d code).low = natural (singleValue d code).high

theorem equalDigits (d : CurrencyDigits) {code : Text} (ok : Intl.Catalogue.currency code = true) :
    Single d code := by
  have live : Ready (singleHeap code) := ready _ _
  exact ⟨constructed _ _ _ ok,reflected _ _ live,reflected _ _ (after _ _ live),
    by change 19 ≠ 20; decide,congrArg natural (standard d code)⟩

def Expected.high (e : Expected) (n : Notation) :=
  if ascii n.label ≠ e.equal then e.other else e.same

def correct (e : Expected) (n : Notation) :=
  decide (n ≠ .omitted) && decide (e.low = 0) && decide (e.high n = upper n)

structure Row (d : CurrencyDigits) (e : Expected) (n : Notation) (c : Text) : Prop where
  made : Constructed d n c .newUS
  resolved : Reflected (result d n c) (stage .newUS (bag n c))
  minimum : natural (result d n c).low = natural e.low
  maximum : natural (result d n c).high = natural (e.high n)

theorem row (d : CurrencyDigits) {e : Expected} {n : Notation} {c : Text}
    (ok : correct e n = true) (valid : Intl.Catalogue.currency c = true) : Row d e n c := by
  simp only [correct,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨constructed _ _ _ valid,reflected _ _ (ready _ _),?_,?_⟩
  · rw [nonstandard d ok.1.1,ok.1.2]
  · rw [nonstandard d ok.1.1,ok.2]

inductive Each {α} (P : α → Prop) : List α → Prop where
  | nil : Each P []
  | cons : P x → Each P xs → Each P (x::xs)

theorem each {α} {xs : List α} {p : α → Bool} {P : α → Prop}
    (all : xs.all p = true) (go : ∀ x, p x = true → P x) : Each P xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    exact .cons (go x all.1) (ih all.2)

def verify : Program → Bool
  | .single c => Intl.Catalogue.currency c
  | .grid ns cs e => !ns.isEmpty && !cs.isEmpty &&
    ns.all (correct e) && cs.all Intl.Catalogue.currency

def Passed : Program → Prop
  | .single c => ∀ d, Single d c
  | .grid ns cs e => ns.isEmpty = false ∧ cs.isEmpty = false ∧
    ∀ d, Each (fun n => Each (Row d e n) cs) ns

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  cases p with
  | single c => exact fun d => equalDigits d ok
  | grid ns cs e =>
    simp only [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact ⟨ok.1.1.1,ok.1.1.2,fun d =>
      each ok.1.2 fun _ yes => each ok.2 fun _ good => row d yes good⟩

end JsProof.Test262.IntlStyleDigits
