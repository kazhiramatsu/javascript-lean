import ObjectDelete
import Test262RegExpTextSeparatorCall
import Test262RegExpInvalidRealm
import Test262RegExpExecRealm
import Test262RegExpLiveCursor

/-! A fresh Script realm with the built-in split methods and distinct
error constructors. Deletion removes the actual configurable getter
without invoking it in either Script mode (ECMA-262 §§10.1.10, 13.5.1). -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitDeleted
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpActions (Prototype prototype prototype_read)

def errorCtor := RegExpTextSeparator.initial.nodes.length
def syntaxCtor := errorCtor + 2
def syntaxPrototype := syntaxCtor + 1
def typeCtor := errorCtor + 4

def initial : World :=
  let h := RegExpTextSeparator.initial
  let g := (h.node globalId).getD {}
  let root := (g.put (key "SyntaxError") (BoxedBrand.link syntaxCtor)).put
    (key "TypeError") (BoxedBrand.link typeCtor)
  let a := ((h.setNode globalId root).allocate
    (RegExpInvalid.constructor functionPrototype (errorCtor+1))).2
  let b := (a.allocate (RegExpInvalid.origin 0 errorCtor)).2
  let c := (b.allocate (RegExpInvalid.constructor errorCtor syntaxPrototype)).2
  let d := (c.allocate (RegExpInvalid.origin (errorCtor+1) syntaxCtor)).2
  let e := (d.allocate (RegExpInvalid.constructor errorCtor (typeCtor+1))).2
  (e.allocate (RegExpInvalid.origin (errorCtor+1) typeCtor)).2

def slot := Strings.Protocol.flags
def owner := StringFlags.prototype
def before := (initial.node owner).getD {}
def erased := initial.setNode owner (before.erase slot)
def named (syntaxExpected : Bool) : Lookup :=
  if syntaxExpected then ⟨globalId,key "SyntaxError",.object syntaxCtor⟩
  else ⟨globalId,key "TypeError",.object typeCtor⟩
def caught (i : ObjectId) : Lookup := ⟨i,key "constructor",.object syntaxCtor⟩

theorem deleted (strict syntaxExpected : Bool) :
    Prototype initial initial ∧ initial.node owner = some before ∧
    before.own slot = some (.accessor (some StringFlags.accessor) none false true) ∧
    Deletion.Removed initial owner slot (.normal true,erased) ∧
    Deletion.enforce strict (.normal true,erased) = (.normal true,erased) ∧
    (named syntaxExpected).Read erased ∧ syntaxCtor ≠ typeCtor :=
  ⟨prototype_read rfl,rfl,rfl,.erase (o := before) rfl rfl rfl,rfl,
    by cases syntaxExpected <;> exact Lookup.read rfl,by decide⟩

end JsProof.Test262.RegExpSplitDeleted
