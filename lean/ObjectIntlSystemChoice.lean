import ObjectIntlCollatorRequestedOptions
import ObjectIntlNumeralReadback
import ObjectArrayDenseFilter

/-!
Recover the data-dependent numbering-system subset from actual
ResolveLocale results. Equality with the requested extension is
equivalent to support, even when the locale already defaults to it.
No locale's support table is built into the proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SystemChoice
open Values (Text)
open Options (ascii)
open Numeral (Catalog resolve Readback readback)
open Locales (text)
open CollatorRequested (Base appended)
open ArrayCallback (boolean)
open ArrayCallback.DenseFilter (keep Filtered execute)

inductive Kind where
  | latin | arabic
  deriving Repr, Lean.ToExpr, DecidableEq

def Kind.name : Kind → Text
  | .latin => ascii "latn"
  | .arabic => ascii "arab"

def Kind.suffix : Kind → Text
  | .latin => ascii "-u-nu-lATn"
  | .arabic => ascii "-u-nu-Arab"

def joined (b : Base) (x : Kind) := Numeral.tag b.tag x.name
def pieces (b : Base) (x : Kind) := appended b [ascii "u",ascii "nu",x.name]

structure Tag (b : Base) (x : Kind) : Prop where
  option : LocaleOptions.inType x.name = true
  request : Language.parts (joined b x) = pieces b x
  mixed : Language.parts (b.tag ++ x.suffix) = pieces b x

theorem tag (b : Base) (x : Kind) : Tag b x := by
  cases b <;> cases x <;> exact ⟨rfl,rfl,rfl⟩

def choices := [Kind.latin,.arabic]
def available (d : Catalog) := choices.filter fun x => d.supports x.name
def items (xs : List Kind) := xs.map fun x => text x.name

theorem via {d : Catalog} (b x : Text) :
    (resolve d ⟨b,some x,none⟩).system = x ↔ d.supports x = true := by
  cases yes : d.supports x with
  | true => rw [Numeral.requested yes];exact ⟨fun _ => rfl,fun _ => rfl⟩
  | false =>
    have different : d.defaultSystem ≠ x := by
      intro eq
      subst x
      exact Bool.noConfusion (d.available.symm.trans yes)
    change (Numeral.stage d (some x)).system = x ↔ _
    rw [Numeral.stage,ite_eq_right (by rw [yes];decide)]
    exact ⟨fun eq => False.elim (different eq),fun h => Bool.noConfusion h⟩

def callback (d : Catalog) (b : Base) : Value → Value
  | .primitive (.text x) => boolean (ArraySearch.equal .indexOf
      (text (resolve d ⟨b.tag,some x,none⟩).system) (text x))
  | _ => .undef

theorem keeps (d : Catalog) (b : Base) (x : Text) :
    keep (callback d b) (text x) = d.supports x := by
  change decide (text (resolve d ⟨b.tag,some x,none⟩).system = text x) = _
  cases ok : d.supports x with
  | true => exact decide_eq_true (congrArg text ((via b.tag x).mpr ok))
  | false =>
    apply decide_eq_false
    intro eq
    have same : (resolve d ⟨b.tag,some x,none⟩).system = x := by
      injection eq with e; injection e
    exact Bool.noConfusion (((via b.tag x).mp same).symm.trans ok)

theorem retained (d : Catalog) (b : Base) :
    (items choices).filter (keep (callback d b)) = items (available d) := by
  change [text Kind.latin.name,text Kind.arabic.name].filter _ = _
  rw [List.filter_cons,List.filter_cons,keeps,keeps]
  unfold available choices
  rw [List.filter_cons,List.filter_cons]
  cases d.supports Kind.latin.name <;> cases d.supports Kind.arabic.name <;> rfl

theorem filtered (d : Catalog) (b : Base) {S : Type} {h : Heap S} {i p}
    (call : Calls S) (fn : ObjectId)
    (actual : h.node i = some (ArrayCallback.Dense.buffer p (items choices))) :
    ∃ t, Filtered call h t i fn (callback d b) p (items choices) (items (available d)) := by
  rw [← retained d b]
  exact execute call fn _ actual (by change 2 ≤ Arrays.maxLength;decide)

end JsProof.Objects.Intl.SystemChoice
