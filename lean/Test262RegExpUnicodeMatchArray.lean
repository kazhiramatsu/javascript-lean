import ObjectRegExpUnicodeArray
import Test262RegExpUnicodeLiteral

/-! Allocate the literal, apply any lastIndex setup to that exact
receiver and observe the actual returned array. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpUnicodeMatch
open Objects
open StringScripts (World)
open RegExpItems (start input driver path inspect Observed every)
open RegExpCursor (prepare Prepared prepared)
open RegExpMatch (resolve Resolved resolved)
open RegExpArrayResult (Classified classify)

def array (p : RegExpItems.Program) : Option (ObjectId × World) := do
  let (c,h) := start p
  let u ← prepare h c.id p.setup
  if resolve u (path c) then
    let (.normal (.object j),t) ← RegExpUnicode.array (driver c p.source.flags) u c.id (input p) | none
    let _ ← t.node j
    return (j,t)
  else none

def Returned (p : RegExpItems.Program) (j : ObjectId) (t : World) :=
  let (c,h) := start p
  ∃ u, Prepared h c.id p.setup u ∧ Resolved u (path c) ∧
    Objects.RegExpMatches.Executed (RegExpUnicode.library (driver c p.source.flags))
      u (.object c.id) (input p) (.normal (.object j),t) ∧ Classified 1 j t

theorem returned (ok : array p = some (j,t)) : Returned p j t := by
  unfold array at ok
  unfold Returned
  generalize start p = site at ok ⊢
  obtain ⟨c,h⟩ := site
  obtain ⟨u,prep,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next found =>
    obtain ⟨⟨code,v⟩,called,rest⟩ := Assign.bind_some_iff.mp rest
    cases code with
    | typeError | throwValue => cases rest
    | normal a =>
      cases a with
      | primitive | symbol => cases rest
      | object i =>
        obtain ⟨o,hit,done⟩ := Assign.bind_some_iff.mp rest
        cases done
        obtain ⟨trace,origin⟩ := RegExpUnicode.success called
        exact ⟨u,prepared prep,resolved found,trace,classify origin hit⟩
  next => cases rest

def verifyArray (p : RegExpItems.Program) := match array p with
  | some (i,h) => p.goals.all (inspect h i)
  | none => false

def VerifiedArray (p : RegExpItems.Program) :=
  ∃ i h, Returned p i h ∧ ∀ g ∈ p.goals, Observed h i g

theorem array_verified (ok : verifyArray p = true) : VerifiedArray p := by
  unfold verifyArray at ok
  split at ok
  next i h hit =>
    have valid := returned hit
    refine ⟨i,h,valid,every ?_ ok⟩
    unfold Returned at valid
    generalize start p = site at valid
    cases site
    obtain ⟨_,_,_,_,made⟩ := valid
    exact made
  next => cases ok

end JsProof.Test262.RegExpUnicodeMatch
