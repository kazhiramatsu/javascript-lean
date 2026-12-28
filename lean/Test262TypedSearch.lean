import Test262TypedSearchBuild

/-!
An ordered witness for each helper expansion, constructor, query and
observable completion. Live reads share the same backing bytes. A release
during conversion must be the last action on this view.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSearch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open ArraySearch (Method Window Offset)
open TypedArrays.Search (Backing Input SnapshotOf observe run Invoked)
open TypedArrayIndex (Valid Classified route has fetch)
open TypedCtorNew (Made Source)


open DataViews (Bytes)

def Site.check (family : Family) (host : Bool) (site : Site) :=
  decide (site.calls ≠ [] ∧ (host = true → site.calls.length = 1)) &&
  (family.elements true).all site.data.source.valid &&
  site.calls.all (Call.check host (site.data.items family))

def check (withDetach : Bool) (p : Program) :=
  decide (withDetach = p.mode.host ∧ (p.family = .numeric ∨ p.family = .big) ∧
    p.sites ≠ [] ∧ (withDetach = true → p.sites.length = 1)) &&
  p.sites.all (Site.check p.family withDetach)

inductive Queries (xs : Column) (a : Snapshot) : Bool → List Call → Prop where
  | done : Queries xs a false []
  | keep : c.Proved false xs a → Queries xs a false cs → Queries xs a false (c::cs)
  | release : c.Proved true xs a → Queries xs a true [c]

structure Complete (family : Family) (host : Bool) (e : Element) (f : Factory) (le : Bool)
    (site : Site) : Prop where
  nonempty : site.calls ≠ []
  witnessed : ∃ mem : Bytes,
    let d := site.data
    let a := physical d e f le mem
    Made d.source e (d.factory f) le mem ∧ Slot d e f host a ∧
      Stored a (d.items family) ∧ Queries (d.items family) a host site.calls

inductive Sequence (family : Family) (host : Bool) (e : Element) (f : Factory) (le : Bool) :
    List Site → Prop where
  | done : Sequence family host e f le []
  | next : Complete family host e f le s → Sequence family host e f le ss →
      Sequence family host e f le (s::ss)

def Visit (p : Program) (host le : Bool) (e : Element) (f : Factory) :=
  (p.hide = true → LengthEdits e) ∧ Sequence p.family host e f le p.sites

inductive Factories (p : Program) (host half le : Bool) : List Factory → Prop where
  | done : Factories p host half le []
  | next : Visits (fun k => Visit p host le k f) (p.family.elements half) →
      Factories p host half le fs → Factories p host half le (f::fs)

structure Passed (host : Bool) (p : Program) : Prop where
  hooked : host = p.mode.host
  nonempty : p.sites ≠ []
  calls : host = true → p.sites.length = 1
  all : ∀ (flags : Features), (p.mode = .all → flags.immutable = false) →
    ∀ half le, Factories p host half le (p.mode.factories flags)

variable {host : Bool} {p : Program} {e : Element} {f : Factory} {flags : Features}

theorem queries {xs : Column} {a : Snapshot} {cs : List Call}
    (ok : Stored a xs) (only : host = true → cs.length = 1)
    (yes : cs.all (Call.check host xs) = true) : Queries xs a host cs := by
  cases host with
  | true =>
    have len := only rfl
    cases cs with
    | nil => cases len
    | cons c cs =>
      cases cs with
      | nil => exact .release (Call.proved ok (Bool.and_eq_true_iff.mp yes).1)
      | cons => cases len
  | false =>
    induction cs with
    | nil => exact .done
    | cons c cs ih =>
      rw [List.all_cons,Bool.and_eq_true] at yes
      exact .keep (Call.proved ok yes.1) (ih (fun h => by cases h) yes.2)

theorem sequence {family : Family} {ss : List Site}
    (legal : family = .numeric ∨ family = .big) (chosen : family.contains e = true)
    (factory : f ∈ (normalized flags).factories) (le : Bool)
    (yes : ss.all (Site.check family host) = true) : Sequence family host e f le ss := by
  induction ss with
  | nil => exact .done
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true] at yes
    have ok := yes.1
    rw [Site.check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all] at ok
    have valid := ok.1.2 e ((family.admitted e true).mpr ⟨chosen,.inl rfl⟩)
    obtain ⟨mem,ready⟩ := Data.prepared factory valid le
    have data := stored ready (s.data.corresponds legal chosen)
    exact .next ⟨ok.1.1.1,mem,ready,slot ready host,data,queries data ok.1.1.2 ok.2⟩ (ih yes.2)

theorem ordered {half le : Bool} {fs : List Factory}
    (ready : ∀ f ∈ fs,
      Visits (fun k => Visit p host le k f) (p.family.elements half)) :
    Factories p host half le fs := by
  induction fs with
  | nil => exact .done
  | cons f fs ih => exact .next (ready f (.head _)) (ih fun x h => ready x (.tail _ h))

theorem verified (ok : check host p = true) : Passed host p := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨hooked,legal,sites,count⟩,yes⟩ := ok
  refine ⟨hooked,sites,count,fun flags off half le => ordered ?_⟩
  intro f selected
  apply TypedArrayFamily.visits_iff.mpr
  intro e seen
  exact ⟨fun _ => installed e,sequence legal ((p.family.admitted e half).mp seen).1
    (member off selected) le yes⟩

def verify := check false

def PassWith (withDetach strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed withDetach p

def Pass := PassWith false

theorem both {withDetach : Bool} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : check withDetach p = true) (mode : Bool) :
    PassWith withDetach mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  both bind comment lex read checked mode
end JsProof.Test262.TypedSearch
