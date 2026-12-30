import Test262IntlLocaleOriginalRead
import ObjectIntlLocaleOriginalObserve
import Test262IntlConstructionFacts

/-!
Every comparison has a constructor derivation and its member reads.
Every negative assertion excludes the original tag independently of
all option getters and witnesses a fresh exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleOriginal
open Values Objects


open Intl.LocaleOriginal
open IntlConstruction (Selected initial typeofCtor callable ctor)
open Intl.Locales (text)

def positive (q : Good) :=
  (update q.1 q.2.1).any fun x => matchAll q.2.1 x q.2.2

def verify (p : Program) :=
  p.good.all positive && !p.bad.isEmpty && p.bad.all (fun q => malformed q.1)

inductive Compared : List Good → Prop where
  | done : Compared []
  | more : Allocated a s → Updated s a x → Observed a x v →
      Compared rest → Compared ((s,a,v)::rest)

def Gate (s : Text) : Option Changes → Prop
  | some a => Allocated a s ∧ update s a = none
  | none => Intl.Subclass.Uses .locale Intl.TagOrder.base 3 2 [text s]

inductive Rejected : List Bad → Prop where
  | done : Rejected []
  | more : Gate s a → RangeFailure s → Rejected rest → Rejected ((s,a)::rest)

structure Passed (p : Program) : Prop where
  present : Selected .locale (initial .locale)
  type : IntrinsicType.typeOf callable (.object ctor) = GeneratorMeta.str "function"
  compared : Compared p.good
  nonempty : p.bad ≠ []
  rejected : Rejected p.bad

theorem compared {gs : List Good} (ok : gs.all positive = true) : Compared gs := by
  induction gs with
  | nil => exact .done
  | cons g gs ih =>
    obtain ⟨s,a,v⟩ := g
    rw [List.all_cons,Bool.and_eq_true] at ok
    have pos : (update s a).any (fun x => matchAll a x v) = true := ok.1
    cases e : update s a with
    | none => rw [e] at pos; cases pos
    | some x =>
      rw [e] at pos
      exact .more (allocated a s) (updated e) (observed pos) (ih ok.2)

theorem rejected {bs : List Bad} (ok : bs.all (fun q => malformed q.1) = true) :
    Rejected bs := by
  induction bs with
  | nil => exact .done
  | cons q bs ih =>
    obtain ⟨s,a⟩ := q
    rw [List.all_cons,Bool.and_eq_true] at ok
    refine .more ?_ (before_options ok.1) (ih ok.2)
    cases a with
    | none => exact (Intl.TagOrder.label s []).allocate
    | some opts => exact ⟨allocated _ _,unavailable ok.1 opts⟩

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨IntlConstruction.selected rfl,typeofCtor,compared ok.1.1,?_,rejected ok.2⟩
  intro empty
  have ne := ok.1.2
  rw [empty] at ne
  cases ne
end JsProof.Test262.IntlLocaleOriginal
