import Test262StringCallback
import ObjectStringReplaceEffects

/-! Primitive-producing methods may increment one in-scope binding,
then return an explicit primitive, create a new symbol, throw a raw
string, or allocate and throw a Test262Error. The same heap relation
applies to all four completions. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCast
open Objects
open Values (Datum Text)
open StringScripts (State World)

inductive Exit where
  | value (v : Datum)
  | symbol
  | message (s : Text)
  | error
  deriving Repr, Lean.ToExpr

structure Method where
  counter : Option String
  exit : Exit
  deriving Repr, Lean.ToExpr

abbrev Registry := List (ObjectId × Method)

def method (fs : Registry) (id : ObjectId) :=
  (fs.find? (fun p => p.1 == id)).map Prod.snd

def finish (h : World) : Exit → Outcome State Objects.Value
  | .value d => (.normal (.primitive d),h)
  | .symbol => (.normal (.symbol (13+h.extra.issued)),{h with extra.issued := h.extra.issued+1})
  | .message text => (.throwValue (.primitive (.text text)),h)
  | .error => StringScripts.raiseError h

def applyMethod (m : Method) (h : World) := do
  let u ← StringScripts.bump m.counter h
  return finish u m.exit

def callable (fs : Registry) (_ : World) : Objects.Value → Bool
  | .object id => (method fs id).isSome || id == 2 || id == 3
  | _ => false

def call (fs : Registry) (h : World) (f self : Objects.Value) (_ : List Objects.Value) :
    Option (Outcome State Objects.Value) :=
  match f with
  | .object id =>
    match method fs id with
    | some m => applyMethod m h
    | none =>
      if id = 2 then some (.normal self,h)
      else if id = 3 then some (.normal (.primitive (.text (Assignments.ascii "[object Object]"))),h)
      else none
  | _ => none

def History (h t : World) :=
  t.extra.locals = h.extra.locals ∧
  ∃ ticks, t.extra.ticks = ticks ++ h.extra.ticks

theorem same (h : World) : History h h := ⟨rfl,[],rfl⟩

theorem composed (a : History h t) (b : History t u) : History h u := by
  obtain ⟨first,x,before⟩ := a
  obtain ⟨second,y,after⟩ := b
  exact ⟨second.trans first,y ++ x,by rw [after,before,List.append_assoc]⟩

theorem bumped (ok : StringScripts.bump name h = some t) : History h t := by
  cases name with
  | none => cases ok; exact same _
  | some id =>
    obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨rfl,[id],rfl⟩

theorem finished (h : World) (e : Exit) : History h (finish h e).2 := by
  cases e <;> exact ⟨rfl,[],rfl⟩

theorem incremented {id : String} (ok : applyMethod ⟨some id,e⟩ h = some out) :
    out.2.extra.ticks = id :: h.extra.ticks := by
  obtain ⟨t,bump,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  cases e <;> exact (StringScripts.incremented bump).1

theorem invoked (ok : call fs h f self args = some out) : History h out.2 := by
  cases f with
  | primitive | symbol => cases ok
  | object id =>
    rw [call] at ok
    split at ok
    next m hit =>
      obtain ⟨t,bump,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact composed (bumped bump) (finished t m.exit)
    next =>
      split at ok
      next => cases ok; exact same _
      next =>
        split at ok
        next => cases ok; exact same _
        next => cases ok

end JsProof.Test262.StringCast
