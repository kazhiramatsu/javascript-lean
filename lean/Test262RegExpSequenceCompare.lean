import Test262RegExpSequenceSetup

/-! Both arrays must have been built and read in the same heap.
After the three property comparisons the guard is checked at
every cursor including the one immediately past the last entry. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSequence
open Objects
open StringScripts (World)
open RegExpArray (make Made inspect Observed observed)
open TopLevel (Env)

def confirm (x : Names) (e : Env) (i : ObjectId) (h : World) (goal : Target) :
    Option World := do
  if reserved x e then
    let y ← expected e goal
    let (j,t) ← make h y
    if inspect t ⟨i,j⟩ y.entries.length none then return t else none
  else none

def Checked (x : Names) (e : Env) (i : ObjectId) (h : World) (goal : Target) (t : World) :=
  ∃ y j a b, Chosen e goal y ∧ Made h y j t ∧ Published x e ⟨i,j⟩ goal y a ∧
    Observed t ⟨i,j⟩ y.entries.length none ∧ Driven x t ⟨i,j⟩ y.entries.length a 0 b ∧
    Frame x ⟨i,j⟩ b y.entries.length

theorem checked (ok : confirm x e i h goal = some t) : Checked x e i h goal t := by
  unfold confirm at ok
  split at ok
  next clean =>
    obtain ⟨y,expected,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨j,w⟩,created,last⟩ := Assign.bind_some_iff.mp more
    dsimp only at last
    split at last
    next good =>
      cases last
      have yes := observed good
      have small := of_decide_eq_true
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).1).1).2
      obtain ⟨a,bindings⟩ := published (ready clean) (chosen expected) ⟨i,j⟩
      obtain ⟨b,done,endAt⟩ := loop yes.elements small bindings.loop
      exact ⟨y,j,a,b,chosen expected,RegExpArray.made created,bindings,yes,done,endAt⟩
    next => cases last
  next => cases ok

end JsProof.Test262.RegExpSequence
