import Test262RegExpLegacyBag
import Test262RegExpLegacyKeys

/-! Each verified assertion sequence must consume a distinct present
key. Alias names share their logical value, but deletion acts on one
property at a time. An index loop expands into nine sequential steps. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpLegacyDescriptor
open Objects
open Values (Text Number)
open Objects.RegExpLegacyAccess
open RegExpLegacyRealm
open IntrinsicOwn (Part Fresh Reads)

open RegExpLegacyBag

structure Want where
  getter : Bool
  setter : Bool
  enumerable : Bool
  configurable : Bool
  deriving DecidableEq, Repr, Lean.ToExpr

def matchesShape (n : Name) : Want := ⟨true,n.setter.isSome,false,true⟩
abbrev Entry := Name × Want

def unused (n : Name) : List Name → Bool
  | [] => true
  | k::ks => decide (n ≠ k) && unused n ks

def checkRows (seen : List Name) : List Entry → Bool
  | [] => true
  | (n,w)::rest => unused n seen && decide (w = matchesShape n) &&
      checkRows (n::seen) rest

inductive Series : Store → List Entry → Store → Prop where
  | done : Series h [] h
  | step (shown : Property h t n) (ok : Series t rest u) :
      Series h ((n,matchesShape n)::rest) u

def Ready (h : Store) (seen : List Name) := ∀ n, unused n seen = true → Own h n

theorem start : Ready fresh [] := fun n _ => ⟨owner,rfl,own n⟩

theorem more {h t n seen} (ready : Ready h seen) (next : Property h t n) :
    Ready t (n::seen) := by
  intro m ok
  rw [unused] at ok
  have both := Bool.and_eq_true_iff.mp ok
  exact next.unaffected m (of_decide_eq_true both.1) (ready m both.2)

theorem series {h seen xs} (ready : Ready h seen) (ok : checkRows seen xs = true) :
    ∃ t, Series h xs t := by
  induction xs generalizing h seen with
  | nil => exact ⟨_,.done⟩
  | cons entry _ ih =>
    obtain ⟨n,w⟩ := entry
    rw [checkRows] at ok
    obtain ⟨both,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨unusedKey,eq⟩ := Bool.and_eq_true_iff.mp both
    have shape := of_decide_eq_true eq
    cases shape
    obtain ⟨t,prop⟩ := property (ready n unusedKey)
    obtain ⟨u,rest⟩ := ih (more ready prop) tail
    exact ⟨u,.step prop rest⟩

inductive Program where
  | sequence (xs : List Entry)
  | loop (w : Want)
  deriving DecidableEq, Repr, Lean.ToExpr

def Program.steps : Program → List Entry
  | .sequence xs => xs
  | .loop w => digits.map fun d => (.capture d,w)

def check (p : Program) := checkRows [] p.steps

def Indexed : Program → Prop
  | .sequence _ => True
  | .loop _ => RegExpLegacyKeys.Visits (fun n => ∃ d, n = .capture d) 1 digits

def Verified (p : Program) := Indexed p ∧ ∃ t, Series fresh p.steps t

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  refine ⟨?_,series start ok⟩
  cases p with
  | sequence _ => trivial
  | loop _ => exact RegExpLegacyKeys.nine fun d => ⟨d,rfl⟩

end JsProof.Test262.RegExpLegacyDescriptor
