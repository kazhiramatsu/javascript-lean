import Test262FunctionNewRun
import Test262ForInGuardLex

/-!
Consume each throw, guard, property assignment, constructor call and inherited method invocation, preserving line terminator restrictions. Unsupported variants reject at the reader boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionNew
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken numberToken booleanToken)
open ForInGuard (ne)
open GeneratorMeta (ascii)

abbrev lex := ForInGuard.lex

namespace Read

abbrev Reader (A : Type) := Tokens → Option (A × Tokens)
abbrev L := List Lexeme

def lit (s : String) := Lexeme.str (ascii s)
def dot (x name : String) : L := [.word x,.dot,.word name]

def failure (suffix : L) (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word "throw"] ts)
  let (_,ts) ← textToken (← take [.word "new",.word "Test262Error",.lp] ts)
  finish (← take (suffix ++ [.rp]) ts)

def guardEnd (suffix : L) (ts : Tokens) : Option Tokens := do
  let ts ← failure suffix (← take [.rp,.lc] ts)
  take [.rc] ts

def rejectIf (condition suffix : L) (ts : Tokens) : Option Tokens := do
  guardEnd suffix (← take ([.word "if",.lp] ++ condition) ts)

def checkChain (base : L) (child : String) (ts : Tokens) : Option Tokens :=
  rejectIf ([.bang,.lp] ++ base ++ [.dot,.word "isPrototypeOf",.lp,.word child,.rp,.rp]) [] ts

def empty (form : Form) (id : String) (ts : Tokens) : Option Tokens :=
  let before : L := match form with
    | .declaration => [.word "function",.word id]
    | .expression => [.word "var",.word id,.eq,.word "function"]
  take (before ++ [.lp,.rp,.lc,.rc,.semi]) ts

def declare (x : String) : Reader Values.Text := fun ts => do
  let (s,ts) ← textToken (← take [.word "var",.word x,.eq] ts)
  pure (s,← take [.semi] ts)

def allocation (id : String) : L :=
  [.word id,.eq,.word "new",.word "__FACTORY",.lp,.rp,.semi]

def inherited (plant : Bool) (form : Form) : Reader Program := fun ts => do
  let label := if plant then "__PLANT" else "__MONSTER"
  let (x,ts) ← declare label ts
  let (other,ts) ← declare (if plant then "__ROSE" else "__PREDATOR") ts
  let ts ← empty form "__PROTO" ts
  let ts ← take [.word "try",.lc,.word "__PROTO",.dot,.word "type",.eq,.word label,.semi,.rc,
    .word "catch",.lp,.word "e",.rp,.lc] ts
  let ts ← take [.rc] (← failure [] ts)
  let ts ← empty form "__FACTORY" ts
  let ts ← take [.word "__FACTORY",.dot,.word "prototype",.eq,.word "__PROTO",.semi,.word "var"] ts
  if plant then
    guard (form = .declaration)
    let ts ← take (allocation "__rose") ts
    let ts ← take [.word "try",.lc,.word "__rose",.lp,.rp,.semi] ts
    let ts ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc] (← failure [] ts)
    let ts ← rejectIf [.bang,.lp,.word "e",.word "instanceof",.word "TypeError",.rp] [.plus,.word "e"] ts
    pure (.noncallable x other,← take [.rc] ts)
  else
    let ts ← take (allocation "__monster") ts
    let ts ← checkChain [.word "__PROTO"] "__monster" ts
    let v := dot "__monster" "type"
    let ts ← rejectIf (v ++ [ne,.word label]) (.plus :: v) ts
    pure (.inheritField form x other,ts)

def fallback (form : Form) : Reader Program := fun ts => do
  let ts ← empty form "__FACTORY" ts
  let v := dot "__FACTORY" "prototype"
  let (n,ts) ← numberToken (← take (v ++ [.eq]) ts)
  let (expected,ts) ← textToken (← take ([.semi,.word "if",.lp,.word "typeof"] ++ v ++ [ne]) ts)
  let ts ← guardEnd ([.plus,.lp,.word "typeof"] ++ v ++ [.rp]) ts
  let ts ← take (.word "var" :: allocation "__device") ts
  pure (.fallback form n expected,← checkChain (dot "Object" "prototype") "__device" ts)

def method (form : Form) : Reader Program := fun ts => do
  let (s,ts) ← match form with
    | .declaration => do
      let (s,ts) ← declare "__CUBE" ts
      pure (s,← empty .declaration "__FACTORY" ts)
    | .expression => do
      let ts ← take [.word "var",.word "__CUBE",.comma,.word "__FACTORY",.comma,.word "__device",
        .semi,.word "__CUBE",.eq] ts
      let (s,ts) ← textToken ts
      pure (s,← take [.semi,.word "__FACTORY",.eq,.word "function",.lp,.rp,.lc,.rc,.semi] ts)
  let ts ← take [.word "__FACTORY",.dot,.word "prototype",.eq,.lc,.word "shape",.colon,.word "__CUBE",
    .comma,.word "printShape",.colon,.word "function",.lp,.rp,.lc,.word "return"] ts
  let ts ← take [.word "this",.dot,.word "shape",.semi,.rc,.rc,.semi] (← tight ts)
  let ts ← if form = .declaration then take [.word "var"] ts else some ts
  let ts ← take (allocation "__device") ts
  let v := dot "__device" "printShape"
  let ts ← rejectIf (v ++ [.same,.word "undefined"]) (.plus :: v) ts
  let call := v ++ [.lp,.rp]
  let ts ← rejectIf (call ++ [ne,.word "__CUBE"]) (.plus :: call) ts
  pure (.method form s,ts)

def created (form : Form) : Reader Program := fun ts => do
  let ts ← empty form "__func" ts
  pure (.created form,← rejectIf (dot "__func" "prototype" ++ [.same,.word "undefined"]) [] ts)

def lengthGuard (x : String) : Reader Nat := fun ts => do
  let field := dot x "length"
  let (n,ts) ← numberToken (← take ([.word "if",.lp] ++ field ++ [ne]) ts)
  pure (n,← guardEnd (.plus :: field) ts)

def arity : Reader Program := fun ts => do
  let (m,ts) ← lengthGuard "__func" (← empty .declaration "__func" ts)
  let ts ← take [.word "function",.word "__gunc",.lp,.word "a",.comma,.word "b",.comma,.word "c",
    .rp,.lc,.rc,.semi] ts
  let (n,ts) ← lengthGuard "__gunc" ts
  pure (.arity m n,ts)

def metadata (form : Form) : Reader Program := fun ts => do
  let x := form.localName
  let ts ← empty form x ts
  let field := dot x "prototype"
  let (name,ts) ← textToken (← take ([.word "if",.lp,.word "typeof"] ++ field ++ [ne]) ts)
  -- Both error messages use __gunc, even in the declaration variant.
  let msg := dot "__gunc" "prototype"
  let ts ← guardEnd ([.plus,.word "typeof"] ++ msg) ts
  let ctor : L := [.dot,.word "constructor"]
  let ts ← rejectIf (field ++ ctor ++ [ne,.word x]) (.plus :: msg ++ ctor) ts
  let did := Lexeme.word "__constructor_was__enumed"
  let ts ← take ([.word "var",did,.semi,.word "for",.lp,.word "__prop",.word "in"] ++ field ++
    [.rp,.lc,.word "if",.lp,.word "__prop",.same,lit "constructor",.rp,did,.eq,.word "true",.semi,.rc]) ts
  pure (.metadata form name,← rejectIf [did] [.plus,did] ts)

def lineage : Reader Program := fun ts => do
  let root := dot "Function" "prototype"
  let ts ← checkChain root "__func" (← empty .declaration "__func" ts)
  pure (.lineage,← checkChain root "__gunc" (← empty .expression "__gunc" ts))

def plain (ts : Tokens) : Option (Program × Tokens) :=
  inherited false .declaration ts <|> inherited false .expression ts <|> inherited true .declaration ts <|>
    fallback .declaration ts <|> fallback .expression ts <|> method .declaration ts <|>
    method .expression ts <|> created .declaration ts <|> created .expression ts <|>
    arity ts <|> metadata .declaration ts <|> metadata .expression ts <|> lineage ts

end Read

end JsProof.Test262.FunctionNew
