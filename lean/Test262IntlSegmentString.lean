import Test262IntlSegmentStringBoundary
import Test262IntlCanonicalData
import ObjectIntlChoice
import ObjectIntlChoicePair

/-!
Bind every row in source order, both array destructuring and argument spread, iterator exhaustion, diagnostic conversion and the final TypeError on a Symbol. No omitted assertion can satisfy the grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentString
open Values Objects


open GeneratorMeta (V ascii)
open Intl.Options.Trials (Input materialized)
open Intl.Options.Choice (Initialized chosen Pair pair)
open IntlSegments (segmenterId slots segmentsProto)

def ids : Nat → Program → List V
  | _,[] => []
  | k,_::ts => .object k :: ids (k+1) ts

theorem length (k xs) : (ids k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih _)

theorem bound (x : Argument) : x.args.length ≤ Arrays.maxLength := by
  cases x with
  | flag b => change 1 ≤ Arrays.maxLength;decide
  | _ => decide

structure RowChecked (r : Row) : Prop where
  fields : ∀ id, Pair id (.object 21) (cell r.expected)
  spread : ∀ id, Input id r.arg.args
  converted : Converted r.arg
  possible : ∃ ps, Candidate r.arg ps
  actual : ∀ ps, Candidate r.arg ps → Collected r.arg ps r.expected

inductive Checked : Nat → Program → List V → Prop
  | done : Checked i [] []
  | visit : RowChecked t → Checked (i+1) ts vs → Checked i (t::ts) (.object i::vs)

def check (r : Row) := decide (r.expected = expected r.arg)

theorem checks (k : Nat) {p} (ok : List.all p check = true) : Checked k p (ids k p) := by
  induction p generalizing k with
  | nil => exact .done
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    have eq : r.expected = expected r.arg := of_decide_eq_true ok.1
    refine .visit ⟨fun id => Intl.Options.Choice.pair _ _ _,fun id => materialized _ _ (bound r.arg),
      converted r.arg,⟨_,possible _⟩,?_⟩ (ih _ ok.2)
    rw [eq]
    exact fun _ candidate => collected candidate

def verify (p : Program) :=
  decide (0 < p.length) && decide (p.length ≤ Arrays.maxLength) && p.all check

structure Passed (p : Program) : Prop where
  locale : IntlCanonical.PassedRow (.tag (ascii "en")) [ascii "en"]
  option : Initialized .granularity (.string (ascii "word")) (ascii "word")
  decimal : NumericText.toNumber (ascii "1.23") = some decimalValue
  nonempty : 0 < p.length
  table : ∀ id, Input id (ids 23 p)
  each : Checked 23 p (ids 23 p)
  raised : ∀ id, Intl.Segments.segment segmentsProto slots (.object segmenterId)
    (.symbol id) (scene []) asInput = some (.typeError,scene [])

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  refine ⟨IntlCanonical.passed (by kernel_rfl),chosen (by kernel_rfl),decimal_read,
    ok.1.1,fun id => materialized _ _ ?_,checks _ ok.2,symbol⟩
  rw [length];exact ok.1.2

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlSegmentString
