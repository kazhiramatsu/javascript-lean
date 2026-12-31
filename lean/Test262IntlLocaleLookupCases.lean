import ObjectIntlLocaleRuntime

/-!
Finite source operations, quantified data. Unmatched locales exercise both
the 2026 fallback and the later draft. All supportedLocalesOf branches in
the nominal schedules require positive evidence for the branch that runs
the comparisons, with distinct prefix and BestFit tests.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLookup
open Values Objects


open Intl.LocaleLookup
open Intl.Options (ascii)

def tag (s : String) (region : Option String := none) (ext : Extension := .absent)
    (writing : Option String := none) : Request := ⟨⟨s,writing,region⟩,ext⟩

def longName := "abcdefgh"
def long := tag longName
def explicitCo := tag longName none (.co "phonebk")
def explicitNu := tag longName none (.nu "arab")
def und := [tag "und",tag "und" (some "US"),tag "und" none .absent (some "Latn"),
  tag "und" (some "US") .absent (some "Latn"),tag "und" none (.ca "gregory"),
  tag "und" (some "US") (.nu "latn")]
def unavailable := [tag "qfz",tag "qga" (some "DE"),tag "qgb" (some "ES"),
  tag "qgc" (some "KR"),tag "qtz" (some "CN")]
def prefixes := [tag "und" (some "BD"),tag "und" (some "SA")]
def unknown := [tag "und",tag "tlh",tag "qfz"]
def supported := ["en","ar","bn","de","es","fi","ja","kn","ko","ln","si","sv","vi","zh"]

inductive Subject where
  | coRoot | undRoot | coValue | nuValue | nuMiss | lookup | best | order | resolve
  deriving DecidableEq, Repr, Lean.ToExpr

structure Test where
  site : Subject
  input : Request
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Program where
  | longCo | root | longNu | byPrefix | byFit | sorted | supported
  deriving DecidableEq, Repr, Lean.ToExpr

def Program.tests : Program → List Test
  | .longCo => [⟨.coRoot,long⟩,⟨.coValue,explicitCo⟩]
  | .longNu => [⟨.nuMiss,long⟩,⟨.nuValue,explicitNu⟩]
  | .root => und.map (.mk .undRoot) ++ unavailable.map (.mk .coRoot)
  | .byPrefix => prefixes.map (.mk .lookup)
  | .byFit => unknown.map (.mk .best)
  | .sorted => ("en" :: "und" :: IntlLocaleLookup.supported.drop 1).map (fun s => ⟨.order,tag s⟩)
  | .supported => IntlLocaleLookup.supported.map (fun s => ⟨.resolve,tag s⟩)

inductive Scope where | fallback | order | resolve
  deriving DecidableEq, Repr, Lean.ToExpr

def Program.scope : Program → Scope
  | .sorted => .order
  | .supported => .resolve
  | _ => .fallback

def Assumptions (d : Data) (r : Request) : Subject → Prop
  | .coRoot => PrefixMiss d.collator r ∧ NeedsDefault d r
  | .undRoot => PrefixMiss d.collator r
  | .nuMiss | .lookup => PrefixMiss d.number r
  | .best => PrefixMiss d.number r ∧ d.number.best r.base.name = none
  | .resolve => Active d r ∧ (d.table r.base.name).sorted ≠ []
  | _ => True

def validCo : Extension → Bool
  | .co _ => false
  | _ => true

def permitted (r : Request) : Subject → Bool
  | .undRoot => decide (r.base.language = "und") && validCo r.keyword
  | .coRoot => validCo r.keyword
  | .coValue => decide (r.keyword = .co "phonebk")
  | .nuValue => decide (r.keyword = .nu "arab")
  | .nuMiss | .lookup | .best => decide (r.keyword = .absent)
  | _ => true

def RowChecks (d : Data) (r : Request) (e : Edition) : Subject → Prop
  | .coRoot => d.co r e = root
  | .undRoot => r.base.language = "und" ∧ d.co r e = root
  | .coValue => d.co r e = [ascii "phonebk"]
  | .nuValue => d.nu r = [ascii "arab"]
  | .nuMiss => d.nu r = [ascii "latn"]
  | .lookup => Matched d.number r .lookup ∧ d.number.filtered r .lookup = [] ∧ d.nu r = [ascii "latn"]
  | .best => Matched d.number r .absent ∧ d.number.filtered r .absent = [] ∧ d.nu r = [ascii "latn"]
  | .order =>
    let xs := d.co r e
    PairCopies xs ∧ ArraySort.Stable (Intl.Info.rows 0 xs) (Intl.Info.rows 0 xs) ∧
      ∀ ys, ArraySort.Stable (Intl.Info.rows 0 xs) ys →
        ys.map ArraySort.Entry.value = xs.map Intl.Locales.text
  | .resolve => Matched d.collator r .absent ∧ d.collator.filtered r .absent = [r.raw] ∧ d.co r e ≠ [] ∧
      ∀ v ∈ d.co r e, Accepted d r v

theorem ordinary {r : Request} (h : validCo r.keyword = true) : Ordinary r := by
  cases eq : r.keyword with
  | absent => exact .inl eq
  | ca v => exact .inr (.inl ⟨v,eq⟩)
  | nu v => exact .inr (.inr ⟨v,eq⟩)
  | co v => rw [eq] at h; cases h

theorem successful (d : Data) {r s} (valid : permitted r s = true)
    (a : Assumptions d r s) (e : Edition) : RowChecks d r e s := by
  cases s <;> dsimp only [permitted,Assumptions,RowChecks] at valid a ⊢
  case coRoot => exact collation_miss a.1 (ordinary valid) a.2 e
  case undRoot =>
    rw [Bool.and_eq_true,decide_eq_true_eq] at valid
    exact ⟨valid.1,collation_miss a (ordinary valid.2) (fun bad => (bad valid.1).elim) e⟩
  case coValue => exact collation_keyword d (of_decide_eq_true valid) e
  case nuValue => exact numeral_keyword d (of_decide_eq_true valid)
  case nuMiss => exact numeral_miss a (of_decide_eq_true valid)
  case lookup =>
    have skipped := direct_lookup a
    exact ⟨evaluated ..,skipped,guarded_numbers (of_decide_eq_true valid) skipped⟩
  case best => exact ⟨evaluated ..,direct_best a.2,numeral_miss a.1 (of_decide_eq_true valid)⟩
  case order => exact ⟨sliced (sorted d r e).1,(sorted d r e).2⟩
  case resolve =>
    exact ⟨evaluated ..,enabled a.1,by rw [row a.1];exact a.2,fun _ hit => accepted a.1 hit⟩

end JsProof.Test262.IntlLocaleLookup
