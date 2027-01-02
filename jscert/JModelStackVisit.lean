import JModelSeries
import Test262StackProbe
import Test262StackGuard
import Test262StackData
import Test262StackNative
import Test262StackBorrow

set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.StackVisit
open Test262
open JsProof.Values (Text)
open Test262.ErrorFamily (Family)
open Test262.StackAccess (Store start)
open Test262.StackProbe (Frame group)
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W} {strict : Bool} {src : String}
  {h t : Store} {fs : List Family}

namespace Probe
open Test262.StackProbe

def check (names : Bool) (msg : Text) (a : Store) (f : Family) (b : Store) :=
  ∃ i u, Made a f msg i u ∧ (if names then EnumChecks u i f msg else OwnChecks u i f msg) ∧
    b = next names u i

theorem each {names : Bool} {msg : Text} :
    Each names msg h fs t ↔ Series.Path (check names msg) h fs t := by
  apply Series.by_steps
  · intro a b
    exact ⟨fun h => by cases h; rfl, fun h => by cases h; exact .done⟩
  · intro a x rest b
    constructor
    · intro path
      cases path with
      | step made checked tail => exact ⟨_,⟨_,_,made,checked,rfl⟩,tail⟩
    · rintro ⟨_,⟨_,_,made,checked,rfl⟩,tail⟩
      exact .step made checked tail

end Probe

namespace Guard
open Test262.StackGuard

theorem loop {x : StackGuard.Test} :
    Loop x h fs t ↔ Series.Path (StackGuard.Step x) h fs t := by
  apply Series.by_steps
  · exact ⟨fun h => by cases h; rfl, fun h => by cases h; exact .done⟩
  · intro a current remaining b
    constructor
    · intro p
      cases p with
      | step action tail => exact ⟨_,action,tail⟩
    · exact fun ⟨_,action,tail⟩ => .step action tail

end Guard

namespace Native
open Test262.StackNative

theorem loop {x : StackNative.Test} :
    Loop x h fs t ↔ Series.Path (StackNative.Step x) h fs t := by
  apply Series.by_steps
  · exact ⟨fun h => by cases h; rfl, fun h => by cases h; exact .done⟩
  · intro a current remaining b
    constructor
    · intro p
      cases p with
      | more action tail => exact ⟨_,action,tail⟩
    · exact fun ⟨_,action,tail⟩ => .more action tail

end Native

namespace Borrow
open Test262.StackBorrow

theorem loop {x : StackBorrow.Op} :
    Loop x h fs t ↔ Series.Path (StackBorrow.Step x) h fs t := by
  apply Series.by_steps
  · exact ⟨fun h => by cases h; rfl, fun h => by cases h; exact .done⟩
  · intro a current remaining b
    constructor
    · intro p
      cases p with
      | step action tail => exact ⟨_,action,tail⟩
    · exact fun ⟨_,action,tail⟩ => .step action tail

end Borrow

namespace Data
open Test262.StackData

theorem loop {x : StackData.Test} :
    Loop x h fs t ↔ Series.Path (fun a f b => Action x f a b) h fs t := by
  apply Series.by_steps
  · exact ⟨fun h => by cases h; rfl, fun h => by cases h; exact .done⟩
  · intro a current remaining b
    constructor
    · intro p
      cases p with
      | step action tail => exact ⟨_,action,tail⟩
    · exact fun ⟨_,action,tail⟩ => .step action tail

def literal (a : Store) (r : Request) (b : Store) := Tested a r.1 r.2.value b

theorem sequence {requests : List Request} :
    Sequence h requests t ↔ Series.Path literal h requests t := by
  apply Series.by_steps
  · exact ⟨fun h => by cases h; rfl, fun h => by cases h; exact .done⟩
  · intro a r rest b
    obtain ⟨tag,p⟩ := r
    constructor
    · intro path
      cases path with
      | step action tail => exact ⟨_,action,tail⟩
    · exact fun ⟨_,action,tail⟩ => .step action tail

end Data

end JsProof.JSCert.Registered.StackVisit
