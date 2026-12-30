import ObjectIntlLocaleTrapsRealm

/-!
One step of CanonicalizeLocaleList with no alias replacement for the
four unextended, canonical language-region tags. Keep missing indices
separate. They trigger HasProperty but no Get or conversion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleTraps
open Values (Text)
open Canonical (Tags)
open Canonical.Effect (Memory Log)
open Options (ascii)
open Assign (indexKey lengthKey)
open Locales (text)

/-- These territory and language codes have no alias replacement in
the selected UTS 35 data. The old no-alias roster in Canonical.Tag
only includes US among these four territories. -/
structure OrdinaryTag (s : Text) : Prop where
  wellFormed : Language.Necessary s
  stable : ∃ lang region, Language.parts s = (lang,[region]) ∧
    lang ∈ [ascii "en",ascii "de"] ∧
    region ∈ [ascii "us",ascii "de",ascii "in",ascii "gb"] ∧ Language.region region = true
  unchanged : Canonical.normalized s = s

theorem ordinaryTag (x : Tag) : OrdinaryTag x.raw := by
  refine ⟨Canonical.envelope ?_,?_,?_⟩
  · cases x <;> rfl
  · cases x with
    | us => exact ⟨ascii "en",ascii "us",rfl,.head _,.head _,rfl⟩
    | de => exact ⟨ascii "de",ascii "de",rfl,.tail _ (.head _),.tail _ (.head _),rfl⟩
    | india => exact ⟨ascii "en",ascii "in",rfl,.head _,.tail _ (.tail _ (.head _)),rfl⟩
    | gb => exact ⟨ascii "en",ascii "gb",rfl,.head _,.tail _ (.tail _ (.tail _ (.head _))),rfl⟩
  · cases x <;> rfl

def length (m : Method) := append m [] .read lengthKey

theorem measured (m : Method) :
    get (initial m) lengthKey = some (.normal (ArrayCallback.indexValue 8),memory m (length m)) := by
  cases m <;> rfl

def hit (m : Method) (k : Nat) (xs : Log) := append m xs .has (indexKey k)
def seen (m : Method) (k : Nat) (xs : Log) := append m (hit m k xs) .read (indexKey k)

inductive Entry (m : Method) (k : Nat) (xs : Log) : Option Tag → Prop where
  | absent :
      Proxies.Presence.Executed presence (memory m xs) 5 (indexKey k) (.normal false,memory m (hit m k xs)) →
      Entry m k xs none
  | present (t : Tag) :
      Proxies.Presence.Executed presence (memory m xs) 5 (indexKey k) (.normal true,memory m (hit m k xs)) →
      get (memory m (hit m k xs)) (indexKey k) = some (.normal (text t.raw),memory m (seen m k xs)) →
      Canonical.render api (memory m (seen m k xs)) (text t.raw) = some (.normal t.raw,memory m (seen m k xs)) →
      OrdinaryTag t.raw → Entry m k xs (some t)

theorem skipped (m : Method) (k : Nat) (xs : Log)
    (pos : k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6) : Entry m k xs none := by
  apply Entry.absent
  apply Proxies.Presence.run_iff.mp
  rcases pos with rfl | rfl | rfl | rfl <;> cases m <;> rfl

def Tag.position : Tag → Nat
  | .us => 1
  | .de => 3
  | .india => 5
  | .gb => 7

theorem present (m : Method) (t : Tag) (xs : Log) : Entry m t.position xs (some t) := by
  refine .present _ (Proxies.Presence.run_iff.mp ?_) ?_ ?_ (ordinaryTag t)
  · cases m <;> cases t <;> rfl
  · cases m <;> cases t <;> rfl
  · cases t <;> rfl

end JsProof.Objects.Intl.LocaleTraps
