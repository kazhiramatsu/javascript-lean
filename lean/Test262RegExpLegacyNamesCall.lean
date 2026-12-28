import Test262RegExpLegacyNamesCode

/-! Both call forms use the same source compiler, slot and resulting
capture layout. String.prototype.match resolves the method on the
subject before allocating the argument. A direct test first creates
the receiver, then reads test and performs RegExpExec. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLegacyNames
open Objects
open Values (Text)
open StringScripts (World)
open RegExpTemplate (text Frame)
open RegExpNameMatch (site invoke Invoked invoked library)
open RegExpNameCreate (Source Created create created)
open RegExpCursor (Method)

structure Request where
  pattern : Text
  subject : Text
  deriving Lean.ToExpr

def Request.literal (r : Request) : Source := ⟨true,⟨r.pattern,some []⟩⟩

def build (r : Request) (h : World) : Option (RegExpNamedContext.Program × Frame × World) := do
  let code ← compile r.pattern []
  let (x,t) ← create layout r.literal h
  return (code,x,t)

structure Built (r : Request) (h : World) (code : RegExpNamedContext.Program)
    (x : Frame) (t : World) : Prop where
  parsed : compile r.pattern [] = some code
  made : Created layout r.literal h x t
  layout_eq : x.pattern = code.layout
  branded : RegExpNameMatch.slots x code x.id = some code

theorem built (ok : build r h = some (code,x,t)) : Built r h code x t := by
  obtain ⟨p,parsed,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨y,u⟩,alloc,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  have fresh := created alloc
  have valid : layout r.pattern [] = some x.pattern := fresh.code
  rw [layout,parsed] at valid
  exact ⟨parsed,fresh,(Option.some.inj valid).symm,(RegExpNameMatch.branded x code).1⟩

def call (r : Request) (h : World) : Option (ObjectId × World) := do
  let u ← StringTrim.locate site h (text r.subject)
  let (code,x,w) ← build r u
  let (.normal (some (.object i)),t) ← invoke x code r.subject w | none
  return (i,t)

def Called (r : Request) (h : World) (i : ObjectId) (t : World) :=
  ∃ u code x w, StringMethodLoan.Resolved site h (text r.subject) u ∧
    Built r u code x w ∧ Invoked x code r.subject w i t

theorem called (ok : call r h = some (i,t)) : Called r h i t := by
  obtain ⟨u,siteHit,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨p,x,w⟩,alloc,last⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,response,endCall⟩ := Assign.bind_some_iff.mp last
  split at endCall
  next =>
    cases endCall
    exact ⟨u,p,x,w,StringTrim.located siteHit,built alloc,invoked response⟩
  next => cases endCall

def test (r : Request) (h : World) (want : Bool) : Option World := do
  let (code,x,w) ← build r h
  if (Method.test.lookup x.id).check w then
    let (.normal b,t) ← RegExpUnit.test (library x code).exec w (.object x.id) (text r.subject) | none
    if b = want then return t else none
  else none

def Tested (r : Request) (h : World) (want : Bool) (t : World) :=
  ∃ code x w, Built r h code x w ∧ (Method.test.lookup x.id).Read w ∧
    let op := (library x code).exec
    Outcome.Follows
      (Strings.Coerced op.strings w (text r.subject) .string op.strings.codec.asText)
      (fun s u => Outcome.Follows (RegExpExec.Executes op u x.id s)
        (fun ans z result => (Objects.Completion.normal ans.isSome,z) = result)) (.normal want,t)

theorem tested (ok : test r h want = some t) : Tested r h want t := by
  obtain ⟨⟨p,x,w⟩,alloc,more⟩ := Assign.bind_some_iff.mp ok
  dsimp only at more
  split at more
  next method =>
    obtain ⟨⟨result,u⟩,run,last⟩ := Assign.bind_some_iff.mp more
    cases result with
    | typeError | throwValue => cases last
    | normal b =>
      dsimp only at last
      split at last
      next eq =>
        cases last
        subst b
        exact ⟨p,x,w,built alloc,RegExpMatch.Lookup.read method,RegExpUnit.test_iff.mp run⟩
      next => cases last
  next => cases more

end JsProof.Test262.RegExpLegacyNames
