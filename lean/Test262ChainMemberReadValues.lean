import Test262ChainMemberProgram

/-!
All operands and all expected values are consumed separately. Only the specified name positions allow function literals. The RegExp spelling has no flags and the optional link must occur outside the literal. All template sites use the no-substitution lexer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainMember
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open ObjectBox (Brand)
open ChainCall (Memory Store)

def lex := ChainCall.Scanner.lex true

namespace Read
open ChainCall.Read (beginning endCheck field returning)
open ChainCall.Scanner (template regexp)

def optional (x : String) : Link V ChainCall.Argument := .next true (.index (str x))

def fieldCommand (d : Datum) (root : Source) (x : String) : Command :=
  .compare d (.follow root [optional x])

def fieldRead (d : Datum) (root : Source) (x : String) (t : Tokens) :
    Option (Command × Tokens) := do
  pure (fieldCommand d root x,← endCheck (← take [Optional.link,.word x] t))

def brackets : Reader Nat := fun ts => do
  let (i,t) ← numberToken (← take [.lb] ts)
  pure (i,← take [.rb] t)

def index (d : Datum) (root : Source) (t : Tokens) : Option (Command × Tokens) := do
  let (i,t) ← brackets (← take [Optional.link] t)
  pure (.compare d (.follow root [.next true (.index (num i))]),← endCheck t)

def declaration : Reader Nat := fun ts => do
  let (x,t) ← field "b" (← take [.word "const",.word "a",.eq] ts)
  pure (x,← take [.semi] t)

def receiver : Reader Command := fun ts => do
  let t ← take [.word "this",Optional.link,.word "a"] (← returning "fn" ts)
  let (d,t) ← beginning (← AsyncFromSync.endFunction t)
  let (n,t) ← field "a" (← take [.word "fn",.dot,.word "call",.lp] t)
  pure (.compare d (.call n),← endCheck (← take [.rp] t))

def primitives : Reader (List Command) := fun ts => do
  let (d,t) ← beginning ts
  let (a,t) ← fieldRead d (.localVar "a") "b" (← take [.word "a"] t)
  let (b,t) ← receiver t
  let (d,t) ← beginning t
  let (s,t) ← textToken t
  let (c,t) ← fieldRead d (.make (.value (.text s))) "a" t
  let (d,t) ← beginning t
  let (nil,t) ← fieldRead d (.make (.value .null)) "a" (← take [.word "null"] t)
  let (d,t) ← beginning t
  let (x,t) ← numberToken (← take [.lb] t)
  let (y,t) ← numberToken (← take [.comma] t)
  let (arr,t) ← index d (.list x y) (← take [.rb] t)
  let (d,t) ← beginning t
  let (n,t) ← field "a" t
  let (obj,t) ← fieldRead d (.make (.record n)) "a" t
  pure ([a,b,c,nil,arr,obj],t)

def namedExpression (k : Names.Kind) : Reader Command := fun ts => do
  let (d,t) ← beginning ts
  let t ← take [.lp] t
  let t ← match k with
    | .cls => take [.word "class",.word "Foo"] t
    | .ordinary => take [.word "function",.word "a",.lp,.rp] t
    | .generator => take [.word "function",.star,.word "a",.lp,.rp] t
    | .asyncFn => do
      take [.word "function",.word "a",.lp,.rp] (← AsyncFromSync.start "async" t)
    | .asyncGenerator => do
      take [.word "function",.star,.word "a",.lp,.rp] (← AsyncFromSync.start "async" t)
  let t ← take [.lc,.rc,Optional.link,.word "name",.rp] t
  pure (fieldCommand d (.name k) "name",← endCheck t)

def names : Reader (List Command) := fun ts => do
  let (a,t) ← namedExpression .ordinary ts
  let (b,t) ← namedExpression .cls t
  let (c,t) ← namedExpression .generator t
  let (d,t) ← namedExpression .asyncFn t
  let (e,t) ← namedExpression .asyncGenerator t
  pure ([a,b,c,d,e],t)

def test : Reader Command := fun ts => do
  let (d,t) ← beginning ts
  let (s,t) ← textToken (← take [regexp,Optional.link,.word "test",.lp] t)
  pure (.compare d (.test s),← endCheck (← take [.rp] t))

def comma (discard : Bool) : Reader Command := fun ts => do
  let (d,t) ← beginning ts
  let (n,t) ← field "a" (← take (if discard then [.lp] else [.lp,.word "undefined",.comma]) t)
  let t ← take (if discard then [.comma,.word "null",.rp] else [.rp]) t
  fieldRead d (.comma discard n) "a" t

def literals : Reader (List Command) := fun ts => do
  let (a,t) ← test ts
  let (d,t) ← beginning t
  let (s,t) ← template t
  let (b,t) ← index d (.make (.value (.text s))) t
  let (c,t) ← comma true t
  let (e,t) ← comma false t
  pure ([a,b,c,e],t)

def subscript : Reader Command := fun ts => do
  let (d,t) ← beginning ts
  let (i,t) ← brackets (← take [.word "arr"] t)
  let t ← take [Optional.link,.word "a"] t
  pure (.compare d (.follow (.localVar "arr")
    [.next false (.index (num i)),optional "a"]),← endCheck t)

def attributeQuery (x : String) : Reader Command := fun ts => do
  let (d,t) ← beginning ts
  let t ← take [.word "obj",.dot,.word x,Optional.link,.word "b"] t
  pure (.compare d (.follow (.localVar "obj")
    [.next false (.index (str x)),optional "b"]),← endCheck t)

def nested : Reader (List Command) := fun ts => do
  let (x,t) ← field "a" (← take [.word "const",.word "arr",.eq,.lb] ts)
  let (a,t) ← subscript (← take [.rb,.semi] t)
  let (b,t) ← subscript t
  let (y,t) ← field "b" (← take [.word "const",.word "obj",.eq,.lc,.word "a",.colon] t)
  let (c,t) ← attributeQuery "a" (← take [.rc,.semi] t)
  let (d,t) ← attributeQuery "c" t
  pure ([.letValue "arr" (.singleton x),a,b,.letValue "obj" (.nested y),c,d],t)

def tag (name : String) : Reader Command := fun ts => do
  let (d,t) ← beginning ts
  let (s,t) ← template (← take [.word name] t)
  let t ← take [Optional.link,.word "a"] t
  pure (.compare d (.follow (.localVar name)
    [.next false (.apply (.tag s)),optional "a"]),← endCheck t)

def templates : Reader (Nat × List Command) := fun ts => do
  let (x,t) ← field "a" (← returning "f2" ts)
  let t ← take [.semi,.rc,.word "function",.word "f3",.lp,.rp,.lc,.rc] t
  let (a,t) ← tag "f2" t
  let (b,t) ← tag "f3" t
  pure ((x,[a,b]),t)

end Read

end JsProof.Test262.ChainMember
