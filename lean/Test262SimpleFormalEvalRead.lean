import Test262SimpleFormal
import Test262LexicalDynamicBody
import Test262AnnexConflictArgument

/-!
Recover the entire inner Script from the decoded argument, including the exact raw directive. Initialization of the object and callback precedes evaluation of the inner source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SimpleFormalEval
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

open FunctionNew (ordinary ordinaryFunction ordinaryPrototype deny)
open TopLevel (Env)
open SimpleFormal (Head head initial freshObject Created created host rx)
open LexicalDynamic (exactDirective directive_iff)
open AnnexConflict (Decoded textArgument)
open GeneratorMeta (unpack)

abbrev lex := AsyncFromSync.lexAll

structure Program where
  code : Text
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "_13_1_37_s",.eq,.lc,.rc,.semi,
    .word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,
    .word "function",.lp,.rp,.lc,.word "eval",.lp] ts
  let (s,ts) ← textToken ts
  let [] ← take [.rp,.semi,.rc,.rp,.semi] ts | none
  pure ⟨s⟩

def inner : SimpleFormal.Reader Head := fun ts => do
  let ts ← take [.str (ascii "use strict"),.semi,.word "_13_1_37_s",.dot,.word "x",.eq] ts
  let (h,ts) ← head ts
  pure (h,← take [.lc,.rc,.semi] ts)

def decode (code : Text) : Option Head := do
  guard (exactDirective code = true)
  textArgument inner [code]

def Parsed (s : Text) (h : Head) :=
  decode s = some h ∧
    (s.take 13 = ascii "'use strict';" ∨ s.take 13 = ascii "\"use strict\";") ∧
    Decoded inner [s] h

theorem decode_iff {s h} : decode s = some h ↔ Parsed s h := by
  constructor
  · intro ok
    refine ⟨ok,?_⟩
    obtain ⟨_,start,body⟩ := unpack ok
    exact ⟨directive_iff.mp (ScopeEval.allowed start),AnnexConflict.text_sound body⟩
  · exact fun ok => ok.1

def slot := key "_13_1_37_s"
def reserved := initial.setNode 4 (host.put slot (TopLevel.varProperty .undef))
def allocated := (reserved.allocate freshObject).2
def posted := allocated.setNode 4 (host.put slot (TopLevel.varProperty (.object 6)))
def during := (ordinary posted "" 0).2

def Ready :=
  GlobalVar.Introduced 4 false initial slot reserved ∧
  reserved.allocate freshObject = (6,allocated) ∧
  GlobalVar.Placed 4 deny false allocated slot (.object 6) posted ∧
  Created ⟨none,[]⟩ "" posted (GlobalVar.env (host.put slot (TopLevel.varProperty (.object 6)))) ∧
  Get deny during 4 rx (.object 4) 1 (.normal (.object 5),during) ∧
  Get deny during 4 slot (.object 4) 1 (.normal (.object 6),during) ∧
  during.node 6 = some freshObject ∧ freshObject.own (key "x") = none

theorem ready : Ready :=
  ⟨GlobalVar.introduced rfl _,rfl,GlobalVar.placed _ rfl _,created ..,
   get_iff.mpr rfl,get_iff.mpr rfl,rfl,rfl⟩

end JsProof.Test262.SimpleFormalEval
