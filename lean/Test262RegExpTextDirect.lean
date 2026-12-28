import Test262RegExpTextEvents
import Test262RegExpAttempt

/-! Direct method receivers are evaluated before the argument.
test uses the exec lookup and the boolean projection. exec requires
an actual allocated match array before allowing the item read. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpText
open Objects
open Values (Text)
open RegExpSetSite (Literal)
open StringScripts (World)
open RegExpCursor (Context Method)
open RegExpSteps (ops)
open RegExpMatch (Lookup)

def first (x : Literal) (arg : Input) (m : Method) (h : World) :
    Option (Context × World × Text) := do
  let (c,t) ← create h x
  if (m.lookup c.id).check t then return (c,t,← value t arg)
  else none

def First (x : Literal) (arg : Input) (m : Method) (h : World)
    (c : Context) (t : World) (s : Text) :=
  Created h x c t ∧ (m.lookup c.id).Read t ∧ Evaluated t arg s

theorem started (ok : first x arg m h = some (c,t,s)) : First x arg m h c t s := by
  obtain ⟨⟨ctx,u⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next fn =>
    obtain ⟨_,v,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨created made,Lookup.read fn,evaluated v⟩
  next => cases rest

def test (x : Literal) (arg : Input) (expected : Bool) (h : World) : Option World := do
  let (c,t,s) ← first x arg .test h
  RegExpAttempt.assertTest true c t s expected

def Tested (x : Literal) (arg : Input) (expected : Bool) (h u : World) :=
  ∃ c t s, First x arg .test h c t s ∧ RegExpAttempt.Tested true c t s expected u

theorem tested (ok : test x arg expected h = some u) : Tested x arg expected h u := by
  obtain ⟨⟨c,t,s⟩,prep,done⟩ := Assign.bind_some_iff.mp ok
  exact ⟨c,t,s,started prep,RegExpAttempt.tested done⟩

def exec (x : Literal) (arg e : Input) (h : World) : Option World := do
  let (c,t,s) ← first x arg .exec h
  let (.normal (some j),u) ← RegExpUnicode.exec ops c.slots t (.object c.id)
    (.primitive (.text s)) | none
  if inspect u j e then some u else none

def Executed (x : Literal) (arg e : Input) (h u : World) :=
  ∃ c t s j, First x arg .exec h c t s ∧
    Outcome.Follows (Strings.Coerced ops.strings t (.primitive (.text s)) .string
      ops.strings.codec.asText)
      (fun text w => RegExpUnicode.Executed .ecma2025 ops c.code w c.id text)
      (.normal (some j),u) ∧ Matched u j e

theorem executed (ok : exec x arg e h = some u) : Executed x arg e h u := by
  obtain ⟨⟨c,t,s⟩,prep,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨r,w⟩,entered,done⟩ := Assign.bind_some_iff.mp rest
  cases r with
  | normal a =>
    cases a with
    | some j =>
      dsimp only at done
      split at done
      next hit =>
        cases done
        exact ⟨c,t,s,j,started prep,(RegExpUnicode.exec_iff c.branded).mp entered,inspected hit⟩
      next => cases done
    | none => cases done
  | _ => cases done

end JsProof.Test262.RegExpText
