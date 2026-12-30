import Test262RegExpNamedIteratorProtocol

/-! Resolve the String method before evaluating the literal.
The matcher in each returned iterator has its own source and flags. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpNamedIterator
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open RegExpMatchAll renaming Result → Iterator
open RegExpNamedSeparator (Literal)
open RegExpTemplate (text)
open StringFlags (matchAll)
open Strings.Protocol (getV Executed)
open RegExpTextCollect (stringSite)
open RegExpNamedSeparator (make Created created)

def enter (x : Site) (s : Text) (h : World) : Option (Iterator × World) := do
  let w ← ready x h
  let (.normal fn,z) ← getV (ops x) w (input x s) | none
  if fn = .object matchAll ∧ (ops x).strings.conversion.callable z fn = true then
    let (.normal q,t) ← RegExpMatchAll.run (matchOps x) z x.self (text s) | none
    guard (linked x s q)
    return (q,t)
  else none

def Entered (x : Site) (s : Text) (h : World) (q : Iterator) (t : World) :=
  Executed .es2025 (ops x) (input x s) h (.normal (some (.object q.id)),t) ∧
  Linked x s q ∧ ∃ w z, Ready x h w ∧ getV (ops x) w (input x s) =
    some (.normal (.object matchAll),z) ∧
    RegExpMatchAll.Applied (matchOps x) z x.self (text s) (.normal q,t)

theorem entered (ok : enter x s h = some (q,t)) : Entered x s h q t := by
  obtain ⟨w,checked,tail⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,got,tail⟩ := Assign.bind_some_iff.mp tail
  split at tail
  next fn z =>
    split at tail
    next both =>
      obtain ⟨out,run,last⟩ := Assign.bind_some_iff.mp tail
      split at last
      next =>
        obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp last
        cases done
        obtain ⟨rfl,callable⟩ := both
        have found := ready_ok checked
        exact ⟨exposed found got callable run,linked_ok (GeneratorMeta.guarded hit),
          w,z,found,got,RegExpMatchAll.run_iff.mp run⟩
      next => cases last
    next => cases tail
  next => cases tail

def originalSource (src : Text) : RegExpTextSeparator.Source := ⟨src,true,false⟩

def start (h : World) (src s : Text) : Option (Site × Iterator × World) := do
  let u ← StringTrim.locate stringSite h (text s)
  let (p,i,r) ← make (originalSource src) u
  let x : Site := ⟨src,i,r.scope,p⟩
  return (x,← enter x s r.heap)

def Started (h : World) (src s : Text) (x : Site) (q : Iterator) (t : World) :=
  ∃ u p i r, StringMethodLoan.Resolved stringSite h (text s) u ∧
    Created (originalSource src) u p i r ∧ x = ⟨src,i,r.scope,p⟩ ∧ Entered x s r.heap q t

theorem started (ok : start h src s = some (x,q,t)) : Started h src s x q t := by
  obtain ⟨u,whereFrom,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨p,i,r⟩,fresh,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,hit,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨u,p,i,r,StringTrim.located whereFrom,created fresh,rfl,entered hit⟩

end JsProof.Test262.RegExpNamedIterator
