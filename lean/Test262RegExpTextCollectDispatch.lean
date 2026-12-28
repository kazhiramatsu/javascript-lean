import Test262RegExpTextCollectDirect

/-! Advance through the selected @@matchAll method once. Retain its
internal iterator state for Array.from and expose only the returned
object identity as the result of String.prototype.matchAll. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextCollect.Direct
open Objects
open Values (Text)
open StringScripts (World)
open RegExpBorrowedText (Call)
open RegExpTextClone (Active Linked activate linked)
open Strings.Protocol (Input getV Executed)
open StringFlags (matchAll)

def enter (x : Call) (s : Text) (h : World) : Option (Active × World) := do
  let w ← checkFlags x h
  let (.normal fn,z) ← getV (ops x) w (input x s) | none
  if fn = .object matchAll ∧ (ops x).strings.conversion.callable z fn = true then
    let (.normal q,t) ← RegExpMatchAll.run (RegExpTextClone.ops x) z x.self (text s) | none
    return (← activate q,t)
  else none

def Entered (x : Call) (s : Text) (h : World) (a : Active) (t : World) :=
  Executed .es2025 (ops x) (input x s) h (.normal (some (.object a.iter.id)),t) ∧
  Linked a ∧ ∃ w z, Guarded x h w ∧ getV (ops x) w (input x s) = some (.normal (.object matchAll),z) ∧
    RegExpMatchAll.Applied (RegExpTextClone.ops x) z x.self (text s) (.normal a.iter,t)

theorem exposed (found : Guarded x h w)
    (got : getV (ops x) w (input x s) = some (.normal (.object matchAll),z))
    (callable : (ops x).strings.conversion.callable z (.object matchAll) = true)
    (applied : RegExpMatchAll.run (RegExpTextClone.ops x) z x.self (text s) = some (.normal q,t)) :
    Executed .es2025 (ops x) (input x s) h (.normal (some (.object q.id)),t) := by
  have delivered : (ops x).strings.conversion.call z (.object matchAll) (input x s).pattern
      (input x s).actuals = some (.normal (.object q.id),t) := by
    change dispatch x z (.object matchAll) x.self [text s] = _
    rw [dispatch,ite_eq_left ⟨rfl,rfl⟩]
    rw [applied];rfl
  obtain ⟨u,v,y,f,rx,read,notNull,converted,global⟩ := found
  change Strings.Protocol.Then ((ops x).strings.isRegExp h x.self)
    (Strings.Protocol.Guarded (ops x) (input x s) x.context.id) _
  refine .normal rx (.normal read ?_)
  rw [Strings.Protocol.Rendered,notNull,ite_eq_right (by decide)]
  refine .normal converted ?_
  rw [Strings.Protocol.Inspected,ite_eq_left global]
  exact .normal got (.called rfl callable delivered)

theorem entered (ok : enter x s h = some (a,t)) : Entered x s h a t := by
  obtain ⟨w,checked,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨lookup,got,tail⟩ := Assign.bind_some_iff.mp tail
  split at tail
  next fn z =>
    split at tail
    next both =>
      obtain ⟨rfl,callable⟩ := both
      obtain ⟨out,run,last⟩ := Assign.bind_some_iff.mp tail
      split at last
      next q y =>
        obtain ⟨active,hit,done⟩ := Assign.bind_some_iff.mp last
        cases done
        obtain ⟨rfl,link⟩ := linked hit
        have found := guarded checked
        exact ⟨exposed found got callable run,link,w,z,found,got,RegExpMatchAll.run_iff.mp run⟩
      next => cases last
    next => cases tail
  next => cases tail

end JsProof.Test262.RegExpTextCollect.Direct
