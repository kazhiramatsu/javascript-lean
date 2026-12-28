import Test262EvalScopesHeritage

/-!
The outer grammar preserves every declaration, route, callback, catch, message and expected primitive. It consumes the entire nested string by invoking the inner grammar. Identifier slots use one consistent spelling disjoint from intrinsic names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalScopes
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open FunctionAccess (Mode)
open Objects.Compound
open EvalResult (Site Engine)
open GeneratorMeta (hidden flag)

namespace Read

def extraObject (name : String) : Reader (Option Text)
  | ⟨.word "var",_⟩ :: ⟨.word "o",_⟩ :: ts => do
    let (s,ts) ← textToken (← take [.eq,.word "new",.word "Object",.lp,.rp,.semi,
      .word "o",.dot,.word name,.eq] ts)
    pure (some s,← take [.semi] ts)
  | ts => some (none,ts)

def check (aliasing : Bool) : Reader (Source × Text) := fun ts => do
  let (arg,ts) ← source aliasing (← take [.word "assert",.lp] ts)
  let (msg,ts) ← textToken (← take [.comma] ts)
  pure ((arg,msg),← take [.rp,.semi] ts)

def localVar (name : String) : Reader Text := fun ts => do
  let ((other,value),ts) ← labelledVar ts
  guard (name = other)
  pure (value,ts)

def checked (base : LabelTest) (aliasing : Bool) : Reader LabelTest := fun ts => do
  let ((code,msg),ts) ← check aliasing ts
  pure ({base with query := code,message := some msg},ts)

def withBody (base : LabelTest) (aliasing : Bool) (inside : Text) : Reader LabelTest := fun ts => do
  let ts ← take [.word "with",.lp,.word "o",.rp,.lc] ts
  let (out,ts) ← checked {base with site := .withObject,inside} aliasing ts
  pure (out,← take [.rc] ts)

def child (base : LabelTest) (aliasing : Bool) : Reader LabelTest := fun ts => do
  let ts ← take [.word "function",.word "foo",.lp,.rp,.lc] ts
  let (inside,ts) ← localVar base.key ts
  let (out,ts) ← checked {base with site := .function,inside} aliasing ts
  pure (out,← take [.rc,.word "foo",.lp,.rp,.semi] ts)

def catcher (base : LabelTest) (aliasing : Bool) : Reader LabelTest := fun ts => do
  let ts ← AsyncFromSync.tight (← take [.word "try",.lc,.word "throw"] ts)
  let ts ← take [.str (ascii "error"),.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc] ts
  let (inside,ts) ← localVar base.key ts
  let (out,ts) ← checked {base with site := .catcher,inside} aliasing ts
  pure (out,← take [.rc] ts)

def nestedBody (base : LabelTest) (aliasing : Bool) : Reader LabelTest := fun ts => do
  guard (!aliasing)
  let (arg,ts) ← source false (← take [.word "var",.word "r",.eq] ts)
  let ts ← take [.semi,.word "assert",.lp,.word "r",.rp,.semi] ts
  pure ({base with query := arg,site := .nested},ts)

def lookup : Reader LabelTest := fun ts => do
  let ((name,outside),ts) ← labelledVar ts
  let ts ← take [.word "function",.word "testcase",.lp,.rp,.lc] ts
  let (obj,ts) ← extraObject name ts
  let (aliasing,ts) ← optionalAlias ts
  let (value,ts) ← localVar name ts
  let base : LabelTest := ⟨name,outside,value,[],.ordinary,⟨false,[]⟩,none⟩
  let (p,ts) ← match obj with
    | some inside => withBody base aliasing inside ts
    | none => checked base aliasing ts <|> child base aliasing ts <|>
        catcher base aliasing ts <|> nestedBody base aliasing ts
  pure (p,← take [.rc,.word "testcase",.lp,.rp,.semi] ts)

def call : Reader Call := fun ts => do
  let direct := match ts with
    | ⟨.word "eval",_⟩ :: _ => true
    | _ => false
  let ts ← if direct then take [.word "eval",.lp] ts else
    take [.lp,.number 0,.comma,.word "eval",.rp,.lp] ts
  let (text,ts) ← textToken ts
  pure (⟨direct,text⟩,← take [.rp] ts)

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def globalReceiver : Reader ThisCase := fun ts => do
  let (arg,ts) ← call (← same ts)
  pure (⟨arg,false,false,false⟩,← take [.comma,.word "this",.rp,.semi] ts)

def functionReceiver : Reader ThisCase := fun ts => do
  let ts ← take [.word "var",.word "thisValue"] ts
  let (initialNull,ts) ← match ts with
    | ⟨.eq,_⟩ :: tail => do pure (true,← take [.word "null"] tail)
    | ts => pure (false,ts)
  let (arg,ts) ← call (← take [.semi,.lp,.word "function",.lp,.rp,.lc,.word "thisValue",.eq] ts)
  let ts ← same (← take [.semi,.rc,.lp,.rp,.rp,.semi] ts)
  let ts ← take [.word "thisValue",.comma] ts
  let (undefined,ts) ← match ts with
    | ⟨.word "undefined",_⟩ :: tail => pure (true,tail)
    | ts => do pure (false,← take [.word "this"] ts)
  pure (⟨arg,true,initialNull,undefined⟩,← take [.rp,.semi] ts)

def expect (name : String) : Reader (Text × Text) := fun ts => do
  let (v,ts) ← textToken (← take [.word name,.comma] (← same ts))
  let (msg,ts) ← textToken (← take [.comma] ts)
  pure ((v,msg),← take [.rp,.semi] ts)

def heritage : Reader Heritage := fun ts => do
  let ts ← take [.word "var",.word "actualStrict",.semi,.word "var",.word "actualNonStrict",.semi] ts
  let (outside,ts) ← textToken (← take [.word "let",.word "x",.eq] ts)
  let (inside,ts) ← textToken (← take [.semi,.lc,.word "let",.word "x",.eq] ts)
  let (first,ts) ← call (← take [.semi,.word "actualNonStrict",.eq] ts)
  let (second,ts) ← call (← take [.semi,.word "actualStrict",.eq] ts)
  let ((a,m),ts) ← expect "actualNonStrict" (← take [.semi,.rc] ts)
  let ((b,n),ts) ← expect "actualStrict" ts
  pure (⟨outside,inside,first,second,a,m,b,n⟩,ts)

end Read

end JsProof.Test262.EvalScopes
