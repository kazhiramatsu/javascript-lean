import Test262RegExpSubclassFunction

/-! Compare the logged arrays against freshly evaluated expected
arrays. Every field is read from the current heap, including the
caller-observed global object or undefined, the capture and the
original subject. Number literals in this profile must be exact. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclassCallback
open Objects
open Values (Text)
open StringScripts (World)
open StringCallbackLog (field Reads field_read number)
open RegExpTemplate (text)
open RegExpSubclass (Rest rest packed)
open Assign (lengthKey indexKey)

structure Expected where
  index : Nat
  matched : Text
  capture : Text
  position : Nat
  deriving Lean.ToExpr

def Expected.values (r : Expected) (strict : Bool) (s : Text) :=
  [receiver strict,text r.matched,text r.capture,number r.position,text s]

def EqualRow (h : World) (i : ObjectId) (strict : Bool) (s : Text) (r : Expected) :=
  Reads h i lengthKey (number 5) ∧ Reads h i (indexKey 0) (receiver strict) ∧
    Reads h i (indexKey 1) (text r.matched) ∧ Reads h i (indexKey 2) (text r.capture) ∧
    Reads h i (indexKey 3) (number r.position) ∧ Reads h i (indexKey 4) (text s)

def compare (h : World) (i : ObjectId) (strict : Bool) (s : Text) (r : Expected) :=
  decide (field h i lengthKey = some (number 5) ∧
    field h i (indexKey 0) = some (receiver strict) ∧
    field h i (indexKey 1) = some (text r.matched) ∧ field h i (indexKey 2) = some (text r.capture) ∧
    field h i (indexKey 3) = some (number r.position) ∧ field h i (indexKey 4) = some (text s))

theorem compared (ok : compare h i strict s r = true) : EqualRow h i strict s r := by
  obtain ⟨n,a,b,c,d,e⟩ := of_decide_eq_true ok
  exact ⟨field_read n,field_read a,field_read b,field_read c,field_read d,field_read e⟩

def assertOne (env : Binding) (s : Text) (h : World) (r : Expected) : Option World := do
  let .object i ← field h env.log (indexKey r.index) | none
  let (j,t) ← rest h (r.values env.strict s)
  if compare t i env.strict s r && compare t j env.strict s r then return t
  none

def Matched (env : Binding) (s : Text) (h : World) (r : Expected) (t : World) :=
  ∃ i j, Reads h env.log (indexKey r.index) (.object i) ∧
    Rest h (r.values env.strict s) j t ∧ EqualRow t i env.strict s r ∧ EqualRow t j env.strict s r

theorem matched (ok : assertOne env s h r = some t) : Matched env s h r t := by
  obtain ⟨_,read,more⟩ := Assign.bind_some_iff.mp ok
  split at more
  next =>
    obtain ⟨⟨_,_⟩,created,last⟩ := Assign.bind_some_iff.mp more
    dsimp only at last
    split at last
    next both =>
      cases last
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
      exact ⟨_,_,field_read read,packed created,compared a,compared b⟩
    next => cases last
  next => cases more

def assertRows (env : Binding) (s : Text) : List Expected → World → Option World
  | [],h => some h
  | r :: rs,h => do assertRows env s rs (← assertOne env s h r)

inductive Matches (env : Binding) (s : Text) : List Expected → World → World → Prop where
  | empty : Matches env s [] h h
  | step : Matched env s h r u → Matches env s rs u t → Matches env s (r :: rs) h t

theorem checkedRows (ok : assertRows env s rs h = some t) : Matches env s rs h t := by
  induction rs generalizing h with
  | nil => cases ok;exact .empty
  | cons r rs ih =>
    rw [assertRows] at ok
    obtain ⟨_,read,more⟩ := Assign.bind_some_iff.mp ok
    exact .step (matched read) (ih more)

end JsProof.Test262.RegExpSubclassCallback
