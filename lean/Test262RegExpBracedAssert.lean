import Test262RegExpBracedFault

/-! Match before evaluating the expected array. Each assertion has
fresh, private objects. No grammar production can retain an identity
or change the intrinsics observed in the next command. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.RegExpBraced
open Objects
open Values (Text Number Datum)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern Class Member Code AnswerId)
open RegExpRawUnits (Rule code inspect Inspected inspected)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)
open Objects.Compound.Power (Engine ExactAt)

structure Probe where
  origin : Origin
  subject : Piece
  want : Option Piece
  deriving Lean.ToExpr

def expectation : Option Piece → Option (Option Text)
  | none => some none
  | some x => do return some (← value x)

inductive Expected (h : World) : Option Piece → Option Text → Prop where
  | null : Expected h none none
  | text : ValueAt h x s → Expected h (some x) (some s)

theorem expected (h : World) (ok : expectation x = some s) : Expected h x s := by
  cases x with
  | none => cases ok; exact .null
  | some v =>
    obtain ⟨t,eq,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .text (read h eq)

def step (q : Probe) : Option World := do
  let (p,i,u) ← launch RegExpRawUnits.initial q.origin
  let subject ← value q.subject
  let (answer,h) ← invoke language p i subject u.heap
  let target ← expectation q.want
  inspect h answer target

inductive Answered (engine : Engine) (q : Probe) : World → Prop where
  | call {p i u s a h target t} :
      Opened engine RegExpRawUnits.initial q.origin p i u →
      ValueAt u.heap q.subject s → Invoked language p i s u.heap a h →
      Expected h q.want target → Inspected h a target t → Answered engine q t

theorem answered (ok : step q = some t) (exact : ExactAt engine 2 24) :
    Answered engine q t := by
  obtain ⟨⟨p,i,u⟩,created,go⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨s,got,next⟩ := Assign.bind_some_iff.mp go
  obtain ⟨⟨answer,h⟩,called,last⟩ := Assign.bind_some_iff.mp next
  obtain ⟨target,want,saw⟩ := Assign.bind_some_iff.mp last
  exact .call (opened created exact) (read _ got) (invoked called)
    (expected _ want) (inspected saw)

end JsProof.Test262.RegExpBraced
