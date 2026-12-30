import Test262StringReplaceGlobalEmpty

/-! A stored RegExp exists before the subject is constructed.
An inline literal is created after method lookup and before the
evaluation of the replacement operand. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open RegExpProtocol (Instance)
open StringPatternBorrow (Frame initial)
open StringReplacePlain (Subject receive Received)
open StringPatternReplace (text)

inductive Input where
  | stored (id : String) (s : Text)
  | literal (m : StringPatternPair.Method) (p : RegExpSyntax.Literal)
  deriving Lean.ToExpr

def beginCall (h : World) (a : Subject) : Option (Text × World) := do
  let (f,t) ← receive h a
  let .primitive (.text s) := f.receiver | none
  let u ← StringPatternBorrow.select f .replace t
  return (s,u)

def Began (h : World) (a : Subject) (s : Text) (u : World) :=
  ∃ f t, Received h a f t ∧ f.receiver = text s ∧ StringPatternBorrow.Selected f .replace t u

theorem began (ok : beginCall h a = some (s,u)) : Began h a s u := by
  obtain ⟨⟨f,t⟩,recv,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  split at rest
  next yes =>
    obtain ⟨_,read,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨f,t,StringReplacePlain.received recv,yes,StringPatternBorrow.selected read⟩
  next => cases rest

def prepare : Input → Option (Text × Instance × World)
  | .stored id s => do
    let (r,h) ← build id
    let (t,u) ← beginCall h (.convert (.text s) false)
    return (t,r,u)
  | .literal m p => do
    let (t,h) ← beginCall initial (.ordinary m false)
    return (t,StringPattern.create p h)

inductive Prepared : Input → Text → Instance → World → Prop where
  | stored {id : String} : Built id r h → Began h (.convert (.text s) false) t u →
      Prepared (.stored id s) t r u
  | literal : Began initial (.ordinary m false) t h → StringPattern.Created p h r u →
      Prepared (.literal m p) t r u

theorem prepared (ok : prepare a = some (s,r,u)) : Prepared a s r u := by
  cases a with
  | stored =>
    obtain ⟨⟨_,_⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨_,_⟩,start,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .stored (built made) (began start)
  | literal m p =>
    obtain ⟨⟨t,h⟩,start,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .literal (began start) (StringPattern.created p h)

end JsProof.Test262.StringReplaceGlobal
