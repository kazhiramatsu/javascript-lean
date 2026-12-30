import Test262RegExpExecColumnsCode

/-! Allocate each regular expression after its syntax and flags have
been checked. The ordinary exec method lookup, coercion and allocation
of the resulting match all precede a later comparison. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2800000
namespace JsProof.Test262.RegExpExecColumns
open Objects
open StringScripts (World)
open Values (Text Datum)
open RegExpBorrowedText (Header Literal Call)
open RegExpExecSlice (LocalResult bound)
open RegExpCursor (Method)
open RegExpMatch (Lookup)
open RegExpExecSlice (invoke invoke_iff Invoked)
open RegExpExecArguments (Saw saw read)

def direct (two : Bool) (r : Literal) (s : Text) (h : World) :
    Option (ObjectId × ObjectId × World) := do
  let code ← compile two r
  let (ctx,t) := RegExpCursor.create ⟨code,r.flags⟩ h
  guard ((Method.exec.lookup ctx.id).check t)
  let (.normal (some i),w) ← invoke ⟨ctx,r,true⟩ (.primitive (.text s)) t | none
  return (ctx.id,i,w)

structure Direct (two : Bool) (r : Literal) (s : Text) (h : World)
    (rx i : ObjectId) (w : World) : Prop where
  call : ∃ (ctx : RegExpCursor.Context) (t : World), compile two r = some ctx.code ∧
    RegExpCursor.create ⟨ctx.code,r.flags⟩ h = (ctx,t) ∧
    ctx.id = rx ∧ h.node rx = none ∧ t.node rx = some StringFlags.literal ∧
    (Method.exec.lookup rx).Read t ∧
    Invoked ⟨ctx,r,true⟩ (.primitive (.text s)) t (.normal (some i),w)

theorem called (ok : direct two r s h = some (rx,i,w)) : Direct two r s h rx i w := by
  obtain ⟨code,syntaxOK,rest⟩ := Assign.bind_some_iff.mp ok
  let c := RegExpCursor.create ⟨code,r.flags⟩ h
  have alloc := RegExpCursor.allocated ⟨code,r.flags⟩ h
  obtain ⟨_,method,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨v,t⟩,hit,last⟩ := Assign.bind_some_iff.mp rest
  cases v with
  | normal a =>
    cases a with
    | none => cases last
    | some =>
      cases last
      exact ⟨c.1,c.2,syntaxOK,rfl,rfl,alloc.1,alloc.2.1,
        Lookup.read (GeneratorMeta.guarded method),invoke_iff.mp hit⟩
  | _ => cases last

structure Captures where
  regex : String
  answer : String
  literal : Literal
  first : Text
  second : Text
  index : Nat
  deriving Lean.ToExpr

def captures (f : Header) (h : World) (d : Captures) : Option World := do
  let (_,i,w) ← direct true d.literal f.subject h
  guard ((read w i (Assign.indexKey 1) (.text d.first) &&
    read w i (Assign.indexKey 2) (.text d.second)) &&
    read w i RegExpUnit.indexKey (.number (.ofNat d.index)))
  return w

def Captured (f : Header) (h : World) (d : Captures) (w : World) :=
  ∃ rx i, Direct true d.literal f.subject h rx i w ∧
    LocalResult d.regex (.object rx) ∧ LocalResult d.answer (.object i) ∧
    Saw w i (Assign.indexKey 1) (.text d.first) ∧ Saw w i (Assign.indexKey 2) (.text d.second) ∧
    Saw w i RegExpUnit.indexKey (.number (.ofNat d.index))

theorem captured (ok : captures f h d = some w) : Captured f h d w := by
  obtain ⟨⟨rx,i,t⟩,hit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,ready,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  obtain ⟨both,position⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded ready)
  obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨rx,i,called hit,bound _ _,bound _ _,saw first,saw second,saw position⟩

end JsProof.Test262.RegExpExecColumns
