import Test262StringLookaheadLiteral

/-! Invoke the built-in @@match on the stored receiver. The context
engine restores the cursor after a successful assertion. The global
match loop then handles zero-length advancement on this same heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringLookahead
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpIterator (globalId functionPrototype)
open RegExpSymbolCall (binding)
open RegExpTemplate (text Frame)
open PrimitiveHome (key)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (number declare Declared declared)
open Objects.Strings
open RegExpPatternSource (Source enter Entered entered library)
open RegExpStrictReset (Method fetch fetched FoundHook)
open Objects.RegExpContext (Rule)
open StringNormalArgument (method found)

def dispatch (x : Frame) (r : Rule) (h : World) (fn receiver : Objects.Value) :
    List Objects.Value → Option (Outcome State Objects.Value)
  | [s] => if fn = .object StringFlags.matcher then
      Objects.RegExpMatches.run (library x r) h receiver s
    else none
  | _ => none

def protocol (x : Frame) (r : Rule) : Strings.Protocol.Ops State :=
  {StringFlags.ops x.scope with strings.conversion.call := dispatch x r}

def locate (p : Program) (x : Frame) (r : Rule) (a : World) : Option World := do
  let (.normal (.object k),u) ←
    Protocol.getV (protocol x r) a (Method.matching.request p.subject x.id) | none
  guard (decide (k = StringFlags.matcher))
  return u

def Located (p : Program) (x : Frame) (r : Rule) (a u : World) :=
  Protocol.getV (protocol x r) a (Method.matching.request p.subject x.id) =
    some (.normal (.object StringFlags.matcher),u)

theorem located (ok : locate p x r a = some u) : Located p x r a u := by
  obtain ⟨_,hit,b⟩ := Assign.bind_some_iff.mp ok
  split at b
  next =>
    obtain ⟨_,test,done⟩ := Assign.bind_some_iff.mp b
    have same := of_decide_eq_true (GeneratorMeta.guarded test)
    cases same
    cases done
    exact hit
  next => cases b

theorem routed (seen : Located p x r a u)
    (ran : Objects.RegExpMatches.run (library x r) u (.object x.id) (text p.subject) =
      some (.normal (.object i),t)) :
    Protocol.Executed .es2025 (protocol x r) (Method.matching.request p.subject x.id)
      a (.normal (some (.object i)),t) :=
  .normal seen (.called (out := (.normal (.object i),t)) rfl rfl ran)

def invoke (p : Program) (x : Frame) (r : Rule) (h : World) : Option (ObjectId × World) := do
  let a ← method Method.matching.site h (text p.subject)
  guard ((binding p.regexp (.object x.id)).check a)
  let u ← locate p x r a
  let (.normal (.object i),t) ←
    Objects.RegExpMatches.run (library x r) u (.object x.id) (text p.subject) | none
  return (i,t)

def Invoked (p : Program) (x : Frame) (r : Rule) (h : World) (i : ObjectId) (t : World) :=
  ∃ a u, StringMethodLoan.Resolved Method.matching.site h (text p.subject) a ∧
    (binding p.regexp (.object x.id)).Read a ∧ Located p x r a u ∧
    Objects.RegExpMatches.Executed (library x r) u (.object x.id) (text p.subject)
      (.normal (.object i),t) ∧
    Protocol.Executed .es2025 (protocol x r) (Method.matching.request p.subject x.id)
      a (.normal (some (.object i)),t)

theorem invoked (ok : invoke p x r h = some (i,t)) : Invoked p x r h i t := by
  obtain ⟨a,lookup,b⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
  obtain ⟨u,e,f⟩ := Assign.bind_some_iff.mp d
  obtain ⟨_,hit,last⟩ := Assign.bind_some_iff.mp f
  split at last
  next =>
    cases last
    exact ⟨a,u,found lookup,Lookup.read (GeneratorMeta.guarded c),located e,
      Objects.RegExpMatches.run_iff.mp hit,
      routed (located e) hit⟩
  next => cases last

end JsProof.Test262.StringLookahead
