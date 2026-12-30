import Test262DateJSONSequenceCall
import Test262NumberText

/-! A caught TypeError has the right constructor in this realm. A user exception is observed by SameValue, including evaluation of its diagnostic concatenation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DateJSONSequence
open Objects Objects.Dates
open Values (Number Text Datum)
open GeneratorMeta (key V str flag num ascii)
open Dates.CallNow (Reading)

def typeFailure (h : H) : Option H :=
  if DateHintRealm.constructorPresent h then
    some (h.allocate (DateRealm.errorObject DateHintRealm.realm)).2
  else none

theorem caught {h t} (ok : typeFailure h = some t) (slots) :
    ∃ w, DateRealm.Caught DateHintRealm.realm ⟨h,slots⟩ w ∧ w.heap = t := by
  unfold typeFailure at ok
  split at ok
  · next valid =>
    cases ok
    let w : W := ⟨h,slots⟩
    obtain ⟨unused,node,slot,pres⟩ := w.pushed (DateRealm.errorObject DateHintRealm.realm) none
    have found := (pres.2 _ _ (of_decide_eq_true valid)).1
    exact ⟨_,⟨_,rfl,unused,node,slot,fun _ =>
      ⟨_,Search.parent node rfl rfl (.own found (Object.own_put _ _ _)),.data⟩⟩,rfl⟩
  · cases ok

def diagnostic (message : Text) (e : Number) : Option Text := do
  let spelling ← NumberText.render e
  guard (message.length + spelling.length ≤ 9007199254740991)
  return message ++ spelling

theorem concatenated {m e s} (ok : diagnostic m e = some s) :
    s = m ++ NumberText.spelling e ∧ s.length ≤ 9007199254740991 := by
  obtain ⟨sp,got,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,size,ret⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨rfl,_⟩ := NumberText.render_iff.mp got
  cases ret
  refine ⟨rfl,?_⟩
  rw [List.length_append]
  exact guarded size

structure Trap where
  checked : Bool
  expected : Nat
  message : Text
  deriving Lean.ToExpr

def handle (h : H) (x : Number) (p : Trap) : Option H := do
  guard (if p.checked then same h.extra.called (.flag true) else true)
  let _ ← diagnostic p.message x
  guard (same (.number x) (.number (.ofNat p.expected)))
  return h

def Handled (h : H) (x : Number) (p : Trap) :=
  (p.checked = true → Harness.Returns (some true) h.extra.called (.flag true)) ∧
  (p.message ++ NumberText.spelling x).length ≤ 9007199254740991 ∧
  Harness.Returns (some true) (.number x) (.number (.ofNat p.expected))

theorem handled {h x p t} (ok : handle h x p = some t) : Handled h x p ∧ h = t := by
  obtain ⟨_,hw,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,diag,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,good,ret⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨rfl,len⟩ := concatenated diag
  cases ret
  refine ⟨⟨?_,len,compared (guarded good)⟩,rfl⟩
  intro yes
  have r := guarded hw
  rw [ite_eq_left yes] at r
  exact compared r

end JsProof.Test262.DateJSONSequence
