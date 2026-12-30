import Test262IntlLanguageTagsSite
import Test262IntlRejectSite
import ObjectArrayDescriptor
import ObjectIntlRows

/-!
The pinned helper starts with three services and appends the three
callable optional services using indexed writes. Distinct names here
refer to their own intrinsic namespace projections. The two forEach
invocations preserve the name order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSupportedLists
open Values Objects


open Intl (Service)
open Intl.Options (Each every each ascii)
open Intl.Locales (text)
open IntlConstruction (ctor roster)
open ArrayCallback.Dense (buffer)
open IntlReject (Exposed)

def name (s : Service) := text (ascii s.name)
def core : List Service := [.collator,.number,.dateTime]
def extra : List Service := [.plural,.relative,.list]
def yes (_ : Objects.Value) := true
def live (_ : Objects.Value) := True

def Append (ss : List Service) (s : Service) :=
  ∀ p, Arrays.Element (buffer p (ss.map name)) ss.length true (Assign.indexKey ss.length)
    (Objects.Properties.Fields.full (.fresh (name s))) (buffer p ((ss ++ [s]).map name))

structure Helper : Prop where
  has : ∀ s ∈ roster, IntlLanguageTags.Entered s
  exposed : ∀ s ∈ roster, Exposed s
  order : roster = core ++ extra
  options : Each (extra.map name) yes live
  plural : Append core .plural
  relative : Append (core ++ [.plural]) .relative
  list : Append (core ++ [.plural,.relative]) .list
  names : Each (roster.map name) yes live

theorem exposed (s : Service) (known : s ≠ .locale) : Exposed s := by
  refine ⟨?_,?_,rfl⟩
  · cases s <;> first | exact .head _ | exact False.elim (known rfl)
  · intro call
    have node : (IntlReject.methodHeap s).node ctor = some (IntlReject.holder s) := rfl
    exact ⟨some ⟨ctor,IntlReject.slot⟩,.own node (Object.own_put ..),.data⟩

theorem helper : Helper := by
  have ok : roster.all (fun s => decide (s ≠ .locale)) = true := rfl
  refine ⟨IntlLanguageTags.member,fun s mem =>
    exposed s (of_decide_eq_true ((Values.checked_all _ _).mp ok s mem)),rfl,
    each (by rfl) (fun _ _ => True.intro),?_,?_,?_,each (by rfl) (fun _ _ => True.intro)⟩
  · intro p; exact Arrays.element_iff.mp rfl
  · intro p; exact Arrays.element_iff.mp rfl
  · intro p; exact Arrays.element_iff.mp rfl
end JsProof.Test262.IntlSupportedLists
