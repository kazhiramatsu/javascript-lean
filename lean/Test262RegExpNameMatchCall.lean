import Test262RegExpNameMatches

/-! Resolve the method before evaluating its literal argument and use
the same resulting allocation for the entire match operation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameMatch
open Objects
open Values (Text)
open StringScripts (World)
open RegExpTemplate (text)
open RegExpNameGrammar (compile layout)
open RegExpNameCreate (Source Created create created)

structure Request where
  subject : Text
  pattern : Text
  flags : Text
  deriving Lean.ToExpr

def Request.literal (r : Request) : Source := ⟨true,⟨r.pattern,some r.flags⟩⟩

def call (r : Request) (h : World) : Option (ObjectId × World) := do
  let u ← StringTrim.locate site h (text r.subject)
  let code ← compile r.pattern r.flags
  let (x,w) ← create layout r.literal u
  let (.normal (some (.object i)),t) ← invoke x code r.subject w | none
  return (i,t)

def Called (r : Request) (h : World) (i : ObjectId) (t : World) :=
  ∃ u code x w, StringMethodLoan.Resolved site h (text r.subject) u ∧
    compile r.pattern r.flags = some code ∧ Created layout r.literal u x w ∧
    x.pattern = code.layout ∧ Invoked x code r.subject w i t

theorem called (ok : call r h = some (i,t)) : Called r h i t := by
  obtain ⟨u,siteHit,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,pattern,rest⟩ := Assign.bind_some_iff.mp more
  obtain ⟨⟨x,w⟩,alloc,last⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,response,endCall⟩ := Assign.bind_some_iff.mp last
  split at endCall
  next =>
    cases endCall
    have fresh := created alloc
    have valid : layout r.pattern r.flags = some x.pattern := fresh.code
    rw [layout,pattern] at valid
    exact ⟨u,p,x,w,StringTrim.located siteHit,pattern,fresh,(Option.some.inj valid).symm,
      invoked response⟩
  next => cases endCall

end JsProof.Test262.RegExpNameMatch
