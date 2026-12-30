import Test262RegExpPointReferenceCompile

/-! The comparison reads the actual capture array from the heap,
including its length. A failed match must instead return null. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpPointReference
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern AnswerId)
open Objects.RegExpContext (Term)
open Objects.RegExpLink (Piece Linked link link_iff)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpGroupView (checkArray ComparedTo compared)
open RegExpSteps (ops)

structure Row where
  source : Text
  subject : Text
  expected : Option (List Text)
  deriving Lean.ToExpr

def contents (xs : List Text) := xs.map Values.Datum.text

def inspect (h : World) : AnswerId → Option (List Text) → Option World
  | none,none => some h
  | some i,some xs => if xs.all Strings.allowed then checkArray h i (contents xs) else none
  | _,_ => none

inductive Inspected (h : World) : AnswerId → Option (List Text) → World → Prop where
  | miss : Inspected h none none h
  | hit : xs.all Strings.allowed = true → ComparedTo h i (contents xs) t →
      Inspected h (some i) (some xs) t

theorem inspected (ok : inspect h a target = some t) : Inspected h a target t := by
  cases a <;> cases target
  · cases ok;exact .miss
  · cases ok
  · cases ok
  · rw [inspect] at ok
    split at ok
    next yes => exact .hit yes (compared ok)
    next => cases ok

def step (r : Realm) (q : Row) : Option Realm := do
  let x ← RegExpRawUnits.delimit q.source
  let (p,i,u) ← createRx language r x
  guard (Strings.allowed q.subject)
  let (a,t) ← invoke language p i q.subject u.heap
  let v ← inspect t a q.expected
  return {u with heap := v}

structure Launched (r : Realm) (q : Row) (x : Literal) (p : Rule)
    (i : ObjectId) (u : Realm) : Prop where
  source : RegExpRawUnits.Delimited q.source x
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
  exact .execute ⟨RegExpRawUnits.delimited source,init,compiled compiledOK,
    Strings.allowed_iff.mp (RegExpRangeInvalid.guarded valid)⟩ (invoked out) (inspected saw)

end JsProof.Test262.RegExpPointReference
