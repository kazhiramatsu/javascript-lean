import ObjectIntlNamedZoneCase
import ObjectIntlDateOffsetReject
import ObjectIntlDateAccess
import ObjectIntlResolvedList
import ObjectIntlLanguageIdAlias
import ObjectIntlResultField

/-!
The three locale inputs used by the zone-only loops. A present timeZone
is read as an ordinary own data property. A failure happens before any
date components are read and a successful constructor keeps all later
option properties absent. No user conversion hooks are needed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NamedZone
open Values (Text)
open Options (ascii)
open Catalogue (Zone Zones)
open Temporal.ISO (zoneName zoneOffset)

open Locales (text)
open DateMirror (Selected throughZone)
open NumericAbrupt (Ready Caught)

inductive Locale where
  | empty | german | implicit
  deriving Repr, Lean.ToExpr, DecidableEq

def Locale.raw (l : Locale) := if l = .german then [ascii "de-de"] else []
def Locale.tags (l : Locale) := if l = .german then [ascii "de-DE"] else []
def tag (s : Text) := (LanguageId.normalize (LanguageId.parse s)).map LanguageId.Entry.render

theorem german :
    LanguageId.Normal (LanguageId.parse (ascii "de-de")) (LanguageId.parse (ascii "de-de")) ∧
    tag (ascii "de-de") = some (ascii "de-DE") :=
  ⟨LanguageId.normalized rfl,rfl⟩

def Collected (l : Locale) : Prop :=
  if l = .implicit then
    Canonical.collectInput Canonical.Box.ops Filter.before .undef =
      some (.normal l.tags,Filter.before)
  else ∀ (h : Heap Unit) i p (call : Calls Unit) (ops : Strings.Ops Unit),
    h.node i = some (ArrayCallback.Dense.buffer p (l.raw.map text)) →
    ResolvedRequest.Traversed tag call ops h i l.raw l.tags

theorem collected (l : Locale) : Collected l := by
  unfold Collected
  split
  · next yes => rw [yes]; exact DateOffset.collected false
  · intro h i p call ops node
    apply ResolvedRequest.traversed call ops node
    · cases l <;> decide +kernel
    · cases l <;> kernel_rfl
    · intro s mem
      cases l with
      | empty | implicit => cases mem
      | german =>
        change s ∈ [ascii "de-de"] at mem
        have eq := List.mem_singleton.mp mem
        subst s
        exact (by decide +kernel : Strings.allowed (ascii "de-de") = true)


def entries (s) := [("timeZone",text s)]

structure Returned (e : Edition) (zs : List Zone) (s expected : Text) : Prop where
  property : DateAccess.Visited (entries s)
  optionRead : Selected "timeZone" s throughZone
  offset : zoneOffset s = none
  named : DateMirror.Zone (registry zs) s
  result : select e s zs = some expected
  readResult : ResultField.Fresh "timeZone" (some (text expected))

structure Rejected (e : Edition) (zs : List Zone) (s : Text) : Prop where
  prefixRead : DateMirror.Refused (registry zs) s
  missing : select e s zs = none
  catches : ∀ h, Ready h → Caught h .range

def candidate (s : Text) := Strings.allowed s && decide (zoneOffset s = none)
def valid (s) := candidate s && zoneName s

theorem returned {xs} {cat : Zones xs} {z s} (hit : z ∈ cat.records)
    (spelling : fold s = z.fold) (ok : valid s = true) (e : Edition) :
    Returned e cat.records s (read e z) := by
  rw [valid,candidate,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  have named : (registry cat.records).has s := by
    refine ⟨ok.2,?_⟩
    rw [present hit spelling]; rfl
  exact ⟨DateAccess.visited _,DateMirror.selected ok.1.1 _ _
    ⟨Options.components ++ ["formatMatcher","dateStyle","timeStyle"],rfl⟩,
    ok.1.2,.named named,found hit spelling _,ResultField.fresh _ _⟩

theorem rejected {zs s} (ok : candidate s = true) (no : Excluded zs s) (e) :
    Rejected e zs s := by
  rw [candidate,Bool.and_eq_true,decide_eq_true_eq] at ok
  have absent : ¬ (registry zs).has s := by
    rintro ⟨_,yes⟩
    rw [missing no] at yes
    cases yes
  exact ⟨DateMirror.refused ok.1 ok.2 absent,by rw [select,missing no];rfl,
    fun _ init => NumericAbrupt.caught init _⟩

end JsProof.Objects.Intl.NamedZone
