import Test262RegExpNamedIteratorNext

/-! Allocate the declared function with its prototype and retain its
binding across invocations. Only the name and the arity are used by
the common function allocator. The two arrow parameters are distinct. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace JsProof.Test262.RegExpNamedIterator
open Objects
open Values (Text Datum)
open StringScripts (World State getter)
open RegExpMatchAll renaming Result → Iterator
open RegExpNamedSeparator (Literal)
open RegExpTemplate (text)
open RegExpMatch (Lookup)
open RegExpIterator (globalId)
open RegExpProtocol (initial)
open RegExpTextCollect (stock arrayId)
open RegExpBorrowedText (define shape Header)
open PrimitiveHome (key)

structure Names where
  helper : String
  iter : String
  expected : String
  captured : String
  observed : String
  deriving Lean.ToExpr

def Names.header (n : Names) : Header :=
  ⟨n.helper,"",[],n.iter,some n.expected⟩

def callee (n : Names) := RegExpBorrowedText.binding n.header

def setup (n : Names) : Option World := do
  let t ← GlobalVar.bindFunction globalId (define initial n.header) (key n.helper)
    initial.nodes.length
  stock t

structure Prepared (n : Names) (h : World) : Prop where
  fresh : initial.node initial.nodes.length = none
  function : (define initial n.header).node initial.nodes.length =
    some (n.header.functionNode (initial.nodes.length+1))
  arity : n.header.arity = 2
  principal : ∃ t, GlobalVar.FunctionBound globalId getter (define initial n.header) (key n.helper)
    initial.nodes.length t ∧ stock t = some h

theorem prepared (ok : setup n = some h) : Prepared n h := by
  obtain ⟨t,created,done⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨fresh,_,node,_⟩ := shape initial n.header
  exact ⟨fresh,node,rfl,t,GlobalVar.functionBound getter created,done⟩

abbrev Expected := List (List Datum)

def contents : Expected → Arrays.Contents
  | [] => .empty
  | ds::tail => .nested (ds.foldr (fun d rest => .item (.primitive d) rest) .empty)
      (contents tail)

def arguments (h : World) (ds : Expected) :=
  RegExpGroupView.factory.create h (contents ds)

end JsProof.Test262.RegExpNamedIterator
