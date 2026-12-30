import Test262RegExpCaseRenderingRealm

/-! Resolve the left-hand base, then the right-hand method. A
successful strict assignment preserves the matcher slot and makes
the borrowed property observable on the regexp receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpCaseRendering
open Objects
open Values (Text)
open StringScripts (World State getter)
open Strings
open Strings.Casing (Direction)
open RegExpDisplay (Render Original)
open RegExpRecompile (Machine)
open RegExpReplacementRendering (compact grouped Admits admits attested)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpMatch (Lookup)
open Assign (bind_some_iff)

def binding (i : ObjectId) : Lookup := ⟨globalId,variableKey,.object i⟩
def member (k : Target) (i : ObjectId) : Lookup := ⟨i,k.site.key,k.site.value⟩

def loan (k : Target) (i : ObjectId) (a : Machine) : Option Machine := do
  if RegExpMatch.resolve a.heap (path k i) then
    let (.normal true,h) ← Objects.set getter a.heap i k.site.key k.site.value (.object i) 3 | none
    if (binding i).check h && (member k i).check h then return {a with heap := h}
  none

structure Borrowed (k : Target) (i : ObjectId) (a m : Machine) : Prop where
  listed : StringGuard.Listed k.intrinsic
  reads : RegExpMatch.Resolved a.heap (path k i)
  writes : Objects.Set getter a.heap i k.site.key k.site.value (.object i) 3 (.normal true,m.heap)
  kept : m.slots = a.slots
  name : (binding i).Read m.heap
  invoked : StringMethodLoan.Resolved k.site m.heap (.object i) m.heap

theorem borrowed (ok : loan k i a = some m) : Borrowed k i a m := by
  unfold loan at ok
  split at ok
  next pathOk =>
    obtain ⟨result,write,rest⟩ := bind_some_iff.mp ok
    split at rest
    next h =>
      split at rest
      next seen =>
        cases rest
        obtain ⟨b,fn⟩ := Bool.and_eq_true_iff.mp seen
        exact ⟨StringGuard.listed _,RegExpMatch.resolved pathOk,set_iff.mpr write,rfl,
          Lookup.read b,.object (Lookup.read fn)⟩
      next => cases rest
    next => cases rest
  next => cases ok

def prepare (k : Target) (s : Text) : Option (ObjectId × Machine) := do
  let (i,a) ← construct k s
  let t ← loan k i a
  if admits t i then return (i,t)
  none

def Prepared (k : Target) (s : Text) (i : ObjectId) (m : Machine) :=
  (∃ a, Constructed k s i a ∧ Borrowed k i a m) ∧
  ∃ code, m.slots i = some ⟨s,[],.units code⟩ ∧
    RegExpReplacementRendering.Pair ⟨s,[]⟩ ⟨code,[]⟩

theorem prepared (ok : prepare k s = some (i,m)) : Prepared k s i m := by
  obtain ⟨⟨j,a⟩,built,rest⟩ := bind_some_iff.mp ok
  obtain ⟨t,transfer,test⟩ := bind_some_iff.mp rest
  split at test
  next accepted =>
    cases test
    have made := constructed built
    have use := borrowed transfer
    obtain ⟨p,installed,_⟩ := slot made
    obtain ⟨_,_,code,seen,both⟩ := attested accepted
    rw [use.kept,installed] at seen
    cases seen
    exact ⟨⟨_,made,use⟩,code,use.kept ▸ installed,both⟩
  next => cases test

end JsProof.Test262.RegExpCaseRendering
