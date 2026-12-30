import Test262IntlArrayNumberRead
import Test262IntlArrayNumberMemory
import ObjectIdentityCompare

/-!
Compare the direct primitive reference with its one-element Array or TypedArray wrapper. The first wraps before the direct call. In the helper, the direct call is first and its result is retained for every callback. Each callback accepts every prior frame preserving the untouched prototype and option object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlArrayNumber
open Values Objects


open Intl.ArrayNumber
open TypedArrays (Element)
open TypedArrayFamily (Factory)
open TypedArrayIndex (Prepared)

abbrev Agrees (h : Store) (reply : Text) (run : Outcome Unit Text → Nat → Prop) :=
  ∀ x y u v cost, run (.normal x,u) cost →
    Invocation.Invoked (method reply) h n key args (.normal y,v) → Identity.same (text x) y = true

def Exact (h : Store) (reply : Text) (run : Outcome Unit Text → Nat → Prop) :=
  ∀ x u cost, run (.normal x,u) cost → (Objects.Completion.normal x,u) = (Objects.Completion.normal reply,boxed h)

theorem agrees {h t : Store} {reply : Text} {run : Outcome Unit Text → Nat → Prop}
    (direct : Formatted h reply) (exactResult : Exact t reply run) : Agrees h reply run := by
  intro x y u v cost ran prim
  have eq := exactResult x u cost ran
  have same := prim.unique direct.1
  cases eq
  cases same
  exact (Identity.same_iff _ _).mpr rfl

def typedRun (s : TypedArrayIndex.Snapshot) (h : Store) (sep reply : Text) :=
  TypedArrays.Locale.Ran (steps (TypedJoin.base s) reply) s.record h sep args

structure Visit (reply : Text) (k : Element) : Prop where
  lookup : TypedRange.Lookup "toLocaleString" TypedLocale.standard (sample.request.layout k factory)
    (record k).capacity
  initialized : ∀ le, ∃ mem, Prepared sample k factory le mem ∧
    (memory k le mem).value 0 = n ∧
    ∀ h, Intl.ArrayNumber.Frame h → ∀ sep, Seen (memory k le mem) h sep reply ∧ Formatted h reply ∧
      Agrees initial reply (typedRun (memory k le mem) h sep reply)

theorem roster {reply : Text} (fit : Text.Representable reply) :
    TypedWindow.Roster .numeric (fun k _ => Visit reply k) := by
  refine TypedWindow.roster fun flags half k kind _ _ => ⟨TypedLocale.lookup _ _, fun le => ?_⟩
  have selected : factory ∈ sample.options flags := by
    change TypedArrayFamily.Factory.passthrough ∈ flags.direct
    rw [flags.only_passthrough]
    exact .head _
  obtain ⟨mem,prepared⟩ := TypedArrayIndex.prepared (flags:=flags) (half:=half)
    (k:=k) checked kind selected le
  exact ⟨mem,prepared,prepared.liveValue rfl 0 (x:=.number (.ofNat 0)) rfl,
    fun h frame sep => by
      have seen := observed prepared frame sep fit
      exact ⟨seen,formatted frame reply,agrees (t:=h) (formatted start reply)
        (fun _ _ _ ran => TypedArrays.Locale.Ran.unique ran seen)⟩⟩

inductive Compared (reply : Text) : Bool → Prop where
  | array : Arrays.literal none [some n] = initial.node 4 →
      (∀ sep, ArrayLocale.Ran (ordinary reply) initial (.object 4) sep args (.normal reply,boxed initial) 1) →
      Formatted initial reply → Formatted (boxed initial) reply →
      (∀ sep, Agrees (boxed initial) reply (ArrayLocale.Ran (ordinary reply) initial (.object 4) sep args)) →
      Compared reply false
  | typed : Formatted initial reply →
      TypedWindow.Roster .numeric (fun k _ => Visit reply k) →
      Compared reply true

def verify (helpers : Bool) (p : Program) := decide (p.typed = helpers)

structure Passed (helpers : Bool) (p : Program) : Prop where
  site : p.typed = helpers
  locale : Intl.Canonical.Admitted tag tag
  optionsRead : Intl.Digits.Access.Read options digits
  exactDigits : Intl.Digits.check digits .decimal = .ok rounded
  same : ∀ reply, Text.Representable reply → Compared reply p.typed

theorem verified {helpers : Bool} {p : Program} (ok : verify helpers p = true) : Passed helpers p := by
  refine ⟨of_decide_eq_true ok,valid,read,concrete,?_⟩
  intro reply fit
  cases p.typed with
  | false =>
    refine .array rfl (fun sep => array start sep fit) (formatted start reply) (formatted start.next reply) ?_
    intro sep
    exact agrees (t:=initial) (formatted start.next reply)
      (fun _ _ _ ran => ArrayLocale.Ran.unique ran (array start sep fit))
  | true => exact .typed (formatted start reply) (roster fit)
end JsProof.Test262.IntlArrayNumber
