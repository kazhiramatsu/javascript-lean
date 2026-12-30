import Test262RegExpRawUnitsSource

/-! The constructor and the two literal forms use the same allocation,
lastIndex initialization and RegExpBuiltinExec machines. Compare the
materialized result array via property reads and SameValue. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpRawUnits
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpSteps (ops)
open RegExpCore (AnswerId Code)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpGroupView (checkArray ComparedTo compared)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)

structure Row where
  origin : Source
  subject : Text
  expected : Option Text
  deriving Lean.ToExpr

def inspect (h : World) : AnswerId → Option Text → Option World
  | none,none => some h
  | some i,some s => if Strings.allowed s then checkArray h i [.text s] else none
  | _,_ => none

inductive Inspected (h : World) : AnswerId → Option Text → World → Prop where
  | miss : Inspected h none none h
  | hit : Text.Representable s → ComparedTo h i [.text s] t → Inspected h (some i) (some s) t

theorem inspected (ok : inspect h a target = some t) : Inspected h a target t := by
  cases a <;> cases target
  · cases ok;exact .miss
  · cases ok
  · cases ok
  · rw [inspect] at ok
    split at ok
    next yes => exact .hit (Strings.allowed_iff.mp yes) (compared ok)
    next => cases ok

def step (r : Realm) (q : Row) : Option Realm := do
  let x ← q.origin.read r.heap
  let (p,i,u) ← createRx language r x
  guard (Strings.allowed q.subject)
  let (a,t) ← invoke language p i q.subject u.heap
  let v ← inspect t a q.expected
  return {u with heap := v}

structure Launched (r : Realm) (q : Row) (x : Literal) (p : Rule)
    (i : ObjectId) (u : Realm) : Prop where
  read : Read r q.origin x
  entered : Entered language r x p i u
  compiled : Compiled x.pattern x.flags p
  argument : Text.Representable q.subject

inductive Step (r : Realm) (q : Row) : Realm → Prop where
  | execute {x p i u a t v} : Launched r q x p i u →
      Invoked language p i q.subject u.heap a t → Inspected t a q.expected v →
      Step r q {u with heap := v}

theorem stepped (ok : step r q = some t) : Step r q t := by
  obtain ⟨x,source,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨p,i,u⟩,made,call⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,valid,go⟩ := Assign.bind_some_iff.mp call
  obtain ⟨⟨a,h⟩,out,last⟩ := Assign.bind_some_iff.mp go
  obtain ⟨v,saw,done⟩ := Assign.bind_some_iff.mp last
  cases done
  have init := entered made
  obtain ⟨_,_,_,_,_,compiledOK,_⟩ := init.initialized
  exact .execute ⟨source_read source,init,(compiled compiledOK).2.2.2,
    Strings.allowed_iff.mp (RegExpRangeInvalid.guarded valid)⟩ (invoked out) (inspected saw)

end JsProof.Test262.RegExpRawUnits
