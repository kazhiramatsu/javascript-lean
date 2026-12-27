import Test262StringMatchCreationSetup

/-! Invoke the selected method on the newly allocated object and
pass the string produced by the receiver conversion. The method
result and the getter side effects determine the next call's state. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringMatchCreation
open Objects
open Values (Text)
open Strings.MatchCreation (Input)
open StringScripts (State World)
open StringFlags (getter matchingKey)

structure Action where
  arg : Input
  subject : Option Text
  expected : Nat
  deriving Repr, Lean.ToExpr

def receiver : Handler → Option Text → Option Objects.Value
  | .returns _,some s => some (.primitive (.text s))
  | .saves v _,none => some v
  | _,_ => none

def count (h : World) := {h with extra.ticks := "count" :: h.extra.ticks}

def save (h : World) (v : Objects.Value) :=
  {h with extra.locals := ⟨"arg",v,false⟩ :: h.extra.locals}

def call (handler : Handler) (h : World) (_this : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [v] => match handler with
    | .returns id => if h.extra.count "count" < 9007199254740991 then
      some (.normal (.object id),count h) else none
    | .saves .. => some (.normal .undef,save h v)
  | _ => none

theorem increments {id : ObjectId} (ran : call (.returns id) h self [v] = some (c,t)) :
    c = .normal (.object id) ∧ t.extra.count "count" = h.extra.count "count" + 1 := by
  rw [call] at ran
  split at ran
  next => cases ran; exact ⟨rfl,rfl⟩
  next => cases ran

theorem captured (ran : call (.saves recv s) h self [v] = some (c,t)) :
    c = .normal .undef ∧ t.extra.read "arg" = some v ∧ t.extra.ticks = h.extra.ticks := by
  cases ran
  exact ⟨rfl,rfl,rfl⟩

def observed (h : World) (v : Objects.Value) : Handler → Prop
  | .returns i => v = .object i
  | .saves _ s => h.extra.read "arg" = some (.primitive (.text s))

def test (h : World) (v : Objects.Value) : Handler → Bool
  | .returns i => decide (v = .object i)
  | .saves _ s => decide (h.extra.read "arg" = some (.primitive (.text s)))

theorem observed_of (ok : test h v handler = true) : observed h v handler := by
  cases handler <;> rw [test,decide_eq_true_eq] at ok <;> exact ok

def step (f : Hook) (r : StringFlags.Realm) (a : Action) : Option StringFlags.Realm := do
  let v ← receiver f.handler a.subject
  let x ← start r v a.arg
  let (.normal (.object fn),h) ← method x | none
  if f.id = fn then
    let (.normal value,t) ← call f.handler h (.object x.id) [.primitive (.text x.subject)] | none
    if test t value f.handler && decide (t.extra.count "count" = a.expected)
      then return {x.realm with heap := t} else none
  else none

def Step (f : Hook) (r : StringFlags.Realm) (a : Action) (t : StringFlags.Realm) :=
  ∃ v x h value, receiver f.handler a.subject = some v ∧ Launched r v a.arg x ∧
    Get (getter x.realm.scope) x.realm.heap x.id matchingKey (.object x.id) 3
      (.normal (.object f.id),h) ∧
    call f.handler h (.object x.id) [.primitive (.text x.subject)] =
      some (.normal value,t.heap) ∧
    observed t.heap value f.handler ∧ t.heap.extra.count "count" = a.expected ∧
    t.scope = x.realm.scope

theorem stepped (ok : step f r a = some t) : Step f r a t := by
  obtain ⟨v,selected,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨x,created,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,fetched,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next fn h =>
    split at rest
    next same =>
      subst fn
      obtain ⟨_,called,rest⟩ := Assign.bind_some_iff.mp rest
      split at rest
      next value _ =>
        split at rest
        next yes =>
          cases rest
          rw [Bool.and_eq_true,decide_eq_true_eq] at yes
          exact ⟨v,x,h,value,selected,launched created,method_iff.mp fetched,called,
            observed_of yes.1,yes.2,rfl⟩
        next => cases rest
      next => cases rest
    next => cases rest
  next => cases rest

end JsProof.Test262.StringMatchCreation
