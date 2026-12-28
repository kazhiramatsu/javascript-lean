import Test262RegExpZeroCell

/-! Observe a returned object's own getter before deciding whether
to advance. The getter can make the existing lastIndex non-writable
or replace its value with an object that throws on numeric conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpZero
open Objects
open Values (Text)
open StringScripts (State World)
open RegExpClosures (localVar Reply unsupported)
open RegExpExec (lastKey)
open RegExpMatchReject (put written)

def mutate (i : ObjectId) (h : World) : Effect → Option World
  | .disable => if RegExpMatch.resolve h RegExpAttributes.method then RegExpCursor.lock h i else none
  | .poison =>
    let (obj,u) := attach h Conversion.valueOfKey
    put u i lastKey (.object obj)

inductive Mutated (i : ObjectId) (h : World) : Effect → World → Prop where
  | disable : RegExpMatch.Resolved h RegExpAttributes.method →
      RegExpCursor.Locked h i t → Mutated i h .disable t
  | poison : attach h Conversion.valueOfKey = (obj,u) →
      Objects.Set StringScripts.getter u i lastKey (.object obj) (.object i) 3
        (.normal true,t) → Mutated i h .poison t

theorem mutated (ok : mutate i h e = some t) : Mutated i h e t := by
  cases e with
  | disable =>
    rw [mutate] at ok
    split at ok
    next path => exact .disable (RegExpMatch.resolved path) (RegExpCursor.locked ok)
    next => cases ok
  | poison =>
    rw [mutate] at ok
    generalize eq : attach h Conversion.valueOfKey = pair at ok
    cases pair
    exact .poison eq (written ok)

def access (i : ObjectId) (e : Effect) (h : World) : Option Reply := do
  let t ← mutate i h e
  let v ← localVar t captured
  return (.normal v,t)

theorem accessed (ok : access i e h = some out) :
    ∃ v t, Mutated i h e t ∧ localVar t captured = some v ∧ out = (.normal v,t) := by
  obtain ⟨t,changed,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,read,done⟩ := Assign.bind_some_iff.mp rest
  cases done;exact ⟨v,t,mutated changed,read,rfl⟩

structure Context where
  id : ObjectId
  fn : ObjectId
  source : RegExpSyntax.Literal
  plan : Plan

def scope (c : Context) : StringFlags.Scope := {slots := [(c.id,c.source.flags)]}

def read (c : Context) : Calls State := fun fn self args h =>
  if localVar h reader = some (.object fn) then
    match c.plan,args with
    | .once e _,[] => (access c.id e h).getD (unsupported h)
    | _,_ => unsupported h
  else if (StringFlags.builtin fn).isSome then StringFlags.getter (scope c) fn self args h
  else unsupported h

theorem observed {c : Context} (mode : c.plan = .once e s)
    (found : localVar h reader = some (.object fn)) (hit : read c fn self [] h = out)
    (supported : out ≠ unsupported h) :
    ∃ v t, Mutated c.id h e t ∧ localVar t captured = some v ∧ out = (.normal v,t) := by
  unfold read at hit
  rw [mode,ite_eq_left found] at hit
  change (access c.id e h).getD (unsupported h) = out at hit
  cases yes : access c.id e h with
  | none =>
    rw [yes] at hit
    exact False.elim (supported hit.symm)
  | some r =>
    rw [yes] at hit
    cases hit;exact accessed yes

theorem capture_preserved (h : World) (k : Key) :
    localVar (attach h k).2 captured = localVar h captured ∧
    localVar (attach h k).2 pending = localVar h pending :=
  ⟨RegExpClosures.frame _ _ _ _ (show poison ≠ captured by decide),
   RegExpClosures.frame _ _ _ _ (show poison ≠ pending by decide)⟩

end JsProof.Test262.RegExpZero
