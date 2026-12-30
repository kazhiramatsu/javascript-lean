import Test262StringBoundGlobalWrite
import Test262LiteralEval

/-! Resolve the bound wrapper first, then the original eval. Admit only
a complete quote-delimited Script using printable ASCII, with no escape
inside the decoded source. There is no call, name or binding in it. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

def permit (s : Text) :=
  s.all (fun c => decide (32 ≤ c ∧ c ≤ 126 ∧ c ≠ 92)) && (LiteralEval.single s).isSome

def argumentReads (name : String) (i : ObjectId) :=
  [binding name (.object i),binding "eval" (.object evalFn)]

def argument (h : World) (name : String) (i : ObjectId) (s : Text) : Option Text := do
  guard (RegExpMatch.resolve h (argumentReads name i))
  LiteralEval.evaluate permit s

def Evaluated (h : World) (name : String) (i : ObjectId) (s value : Text) :=
  Resolved h (argumentReads name i) ∧ permit s = true ∧ LiteralEval.Literal s value

theorem evaluated (ok : argument h name i s = some value) : Evaluated h name i s value := by
  obtain ⟨_,lookup,done⟩ := Assign.bind_some_iff.mp ok
  exact ⟨resolved (GeneratorMeta.guarded lookup),LiteralEval.evaluated done⟩

def localName (id : String) :=
  StringPattern.Parser.safe id && !["Object","Array","toString"].contains id

end JsProof.Test262.StringBoundGlobal
