import Test262RegExpSplitSite

/-! A borrowed split receiver may be a literal or an ordinary object.
Install the inherited Function.prototype[@@hasInstance] independently
of the method and species paths. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSplitCapture
open Objects
open Values (Text)
open StringScripts (World getter proto)
open RegExpIterator (functionPrototype)
open RegExpSplitRealm (holder)
open RegExpSplitSite (install installed assign assigned onHolder)
open SpeciesConstructor (ctorKey)
open Strings.Protocol (flags)

def instanceKey := Key.symbol Symbols.Constant.hasInstance.id
def instanceMethod := RegExpSplitRealm.initial.nodes.length

def initial : World :=
  let h := RegExpSplitRealm.initial
  let f := ((h.node functionPrototype).getD {}).put instanceKey
    (.data (.object instanceMethod) false false false)
  ((h.setNode functionPrototype f).allocate (proto functionPrototype)).2

inductive Source where
  | literal (pat : RegExpParts.Literal)
  | empty
  | converting (text : Text)
  deriving Lean.ToExpr

def Source.scope (src : Source) (i : ObjectId) : StringFlags.Scope :=
  match src with
  | .literal p => {slots := [(i,p.parsed.flags)]}
  | _ => {}

def toText (s : Text) : RegExpMatch.Fields :=
  [(Conversion.toStringKey,.method ⟨none,.give (.atom (.datum (.text s)))⟩)]

def create : Source → Option (ObjectId × World)
  | .empty => some (initial.allocate (proto 0))
  | .literal p =>
    let (c,t) := RegExpCursor.create p.parsed initial
    some (c.id,t)
  | .converting text => do
    let (i,t) := initial.allocate (proto 0)
    let (x,u) := holder t
    let (j,w) ← RegExpMatch.fields u (toText text)
    let o := proto 0 [(ctorKey,.fresh (.object x)),(flags,.fresh (.object j))]
    return (i,w.setNode i o)

structure Site where
  receiver : ObjectId
  owner : ObjectId
  fn : ObjectId

def setup (src : Source) : Option (Site × World) := do
  let (i,t) ← create src
  let (x,u) ← assign i t
  let (j,w) ← install i x u
  return (⟨i,x,j⟩,w)

def Ready (src : Source) (s : Site) (h : World) :=
  ∃ t v u w, create src = some (s.receiver,t) ∧ holder t = (s.owner,v) ∧
    Objects.Set getter v s.receiver ctorKey (.object s.owner) (.object s.receiver) 3
      (.normal true,u) ∧
    RegExpMatch.Resolved u (onHolder s.receiver s.owner false).path ∧
    RegExpMatch.closure u = (s.fn,w) ∧
    Objects.Set getter w s.owner StringMatchIterator.species (.object s.fn) (.object s.owner) 3
      (.normal true,h)

theorem ready (hit : setup src = some (s,h)) : Ready src s h := by
  obtain ⟨⟨i,t⟩,made,rest⟩ := Assign.bind_some_iff.mp hit
  obtain ⟨⟨x,u⟩,first,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨j,w⟩,second,done⟩ := Assign.bind_some_iff.mp rest
  cases done
  obtain ⟨v,fresh,written⟩ := assigned first
  obtain ⟨path,k,built,assigned⟩ := installed second
  exact ⟨t,v,u,k,made,fresh,written,path,built,assigned⟩

def Site.path (s : Site) : List RegExpMatch.Lookup :=
  (onHolder s.receiver s.owner false).path ++
  [⟨s.owner,StringMatchIterator.species,.object s.fn⟩,⟨s.fn,instanceKey,.object instanceMethod⟩]

end JsProof.Test262.RegExpSplitCapture
