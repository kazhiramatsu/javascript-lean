import ObjectIntlFilterInputs
import ObjectIntlResolvedList

/-!
ECMA-402 CanonicalizeLocaleList for direct English, ordinary arrays
of selected unextended languages and objects with absent or explicit length.
An invalid tag and an unsupported but well-formed language are distinct.
The small language roster assumes no alias replacement after lowercasing.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Intl.ConstructorLocales
open Values (Text)
open Options (ascii)
open Canonical (Tags)
open Locales (text)
open Filter (Memory listAPI noArguments)
open Assign (lengthKey indexKey)
open ResolvedRequest (collect traversed Traversed)
open ArrayCallback.Dense (buffer)

def baseNames := ["en","de","ar","fr","sr","xyz"].map ascii

def normalize (s : Text) : Option Text := do
  let (base,parts) := Language.parts s
  guard (Language.language base && parts.isEmpty && Canonical.admitted base baseNames)
  return base

theorem recognized {raw name} (ok : normalize raw = some name) :
    Locales.Plain raw ∧ name = (Language.parts raw).1 ∧ name ∈ baseNames := by
  rw [normalize] at ok
  cases tag : Language.parts raw with
  | mk base parts =>
    rw [tag] at ok
    dsimp only at ok
    by_cases good : (Language.language base && parts.isEmpty &&
        Canonical.admitted base baseNames) = true
    · rw [show guard (Language.language base && parts.isEmpty &&
          Canonical.admitted base baseNames) = (some () : Option Unit) from ite_eq_left good] at ok
      cases ok
      rw [Bool.and_eq_true,Bool.and_eq_true] at good
      refine ⟨⟨?_,?_⟩,rfl,Canonical.admits good.2⟩
      · rw [tag]
        exact good.1.1
      · rw [tag]
        exact List.isEmpty_iff.mp good.1.2
    · rw [show guard (Language.language base && parts.isEmpty &&
          Canonical.admitted base baseNames) = (none : Option Unit) from ite_eq_right good] at ok
      cases ok

inductive Input where
  | omitted
  | direct
  | array (raw : Tags)
  | sized (one : Bool)
  | missing (fromOne : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

def Input.request : Input → Option Tags
  | .omitted | .missing _ | .sized false => some []
  | .direct => some [ascii "en"]
  | .array raw => do
    guard (raw.length ≤ Arrays.maxLength)
    guard (raw.all Strings.allowed)
    collect normalize [] raw
  | .sized true => some [ascii "de"]

def sized (one : Bool) :=
  let o := Filter.record.put (indexKey 0) (.fresh (text (ascii "DE")))
  o.put lengthKey (.fresh (ArrayCallback.indexValue (if one then 1 else 0)))

def missing (fromOne : Bool) :=
  let n := if fromOne then 1 else 0
  let o := Filter.record.put (indexKey n) (.fresh (text (ascii "ja")))
  o.put (indexKey (n+1)) (.fresh (text (ascii "fr")))

def Ordinary (o : Object) (names : Tags) :=
  let h := (noArguments.allocate o).2
  Canonical.collectInput listAPI h (.object noArguments.nodes.length) = some (Completion.normal names,h)

inductive Requested : Input → Tags → Prop where
  | omitted : Canonical.collectInput listAPI noArguments .undef = some (.normal [],noArguments) →
    Requested .omitted []
  | direct : Canonical.collectInput listAPI noArguments (text (ascii "EN")) =
      some (.normal [ascii "en"],(noArguments.allocate (buffer (some 5) [text (ascii "EN")])).2) →
    Requested .direct [ascii "en"]
  | array : (∀ (S : Type) (h : Heap S) call ops p,
      let (i,t) := h.allocate (buffer p (raw.map text))
      Traversed normalize call ops t i raw names) →
    Requested (.array raw) names
  | sized {one} : Ordinary (sized one) names → Requested (.sized one) names
  | missing {fromOne} : Ordinary (missing fromOne) names → Requested (.missing fromOne) names

theorem requested {input : Input} {names} (ok : input.request = some names) :
    Requested input names := by
  cases input with
  | omitted => cases ok; exact .omitted rfl
  | direct => cases ok; exact .direct rfl
  | sized one => cases one <;> cases ok <;> exact .sized rfl
  | missing fromOne => cases fromOne <;> cases ok <;> exact .missing rfl
  | array raw =>
    rw [Input.request] at ok
    by_cases small : raw.length ≤ Arrays.maxLength
    · rw [show guard (raw.length ≤ Arrays.maxLength) = (some () : Option Unit)
        from ite_eq_left small] at ok
      cases fit : raw.all Strings.allowed with
      | false => rw [fit] at ok; cases ok
      | true =>
        rw [fit] at ok
        apply Requested.array
        intro S h call ops p
        exact traversed call ops (h.node_allocate (buffer p (raw.map text))) small ok
          ((Values.checked_all ..).mp fit)
    · rw [show guard (raw.length ≤ Arrays.maxLength) = (none : Option Unit)
        from ite_eq_right small] at ok
      cases ok

end JsProof.Objects.Intl.ConstructorLocales
