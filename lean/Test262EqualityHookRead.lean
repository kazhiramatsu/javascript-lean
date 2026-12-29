import Test262EqualityHookRun
import Test262StringPairRead

/-!
Only Script declarations and direct comparison clients are admitted. Each callback is parsed in full, including the restricted return and throw positions. No computed key other than Symbol.toPrimitive, unbound variable, unexpected callback form, dynamic body, loose identifier alias or trailing unsupported command is accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EqualityHook
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object Descriptor Heap Key)
open AnnexProperty (allowed permit)

abbrev Tokens := Runtime.Tokens
def lex := StringPair.lex

namespace Read
open AsyncFromSync (take textToken numberToken booleanToken)

def throwsBody (t : Tokens) : Option Tokens := do
  take [.word "new",.word "Test262Error",.lp,.rp,.semi] (← AsyncFromSync.start "throw" t)

def assignedMethod := take [.word "y",.lb,.word "Symbol",.dot,.word "toPrimitive",.rb,
  .eq,.word "function",.lp,.rp,.lc]

def hint (t : Tokens) : Option (Body × Tokens) := do
  let t ← take [.word "let",.word "count",.eq,.number 0,.semi,.word "let",.word "obj",
    .eq,.lc,.lb,.word "Symbol",.dot,.word "toPrimitive",.rb,.lp,.word "hint",.rp,.lc] t
  let t ← take [.word "count",.addEq,.number 1,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "hint",.comma] t
  let (s,t) ← textToken t
  let t ← take [.rp,.semi] t
  let t ← take [.number 1,.semi,.rc,.rc,.semi] (← AsyncFromSync.start "return" t)
  pure (.hint s,t)

def declared (t : Tokens) : Option (Body × Tokens) := do
  let t ← take [.word "var",.word "y",.eq] t
  match t with
  | ⟨.word "Object",_⟩::ts =>
    let ts ← take [.dot,.word "defineProperty",.lp,.lc,.rc,.comma,.word "Symbol",.dot,
      .word "toPrimitive",.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc] ts
    pure (.getter,← take [.rc,.rc,.rp,.semi] (← throwsBody ts))
  | _ =>
    let ts ← take [.lc,.rc,.semi] t
    match ts with
    | ⟨.word "var",_⟩::⟨.word "callCount",_⟩::u =>
      let u ← take [.eq,.number 0,.semi,.word "var",.word "thisVal",.comma,.word "args",.semi] u
      let u ← take [.word "callCount",.addEq,.number 1,.semi,.word "thisVal",.eq,
        .word "this",.semi,.word "args",.eq,.word "arguments",.semi,.rc,.semi] (← assignedMethod u)
      pure (.record,u)
    | ⟨.word "var",_⟩::⟨.word "retVal",_⟩::⟨.semi,_⟩::u =>
      let u ← AsyncFromSync.start "return" (← assignedMethod u)
      pure (.relay,← take [.word "retVal",.semi,.rc,.semi] u)
    | _ => pure (.throwing,← take [.rc,.semi] (← throwsBody (← assignedMethod ts)))

def setup (ts : Tokens) : Option (Body × Tokens) :=
  match ts with
  | ⟨.word "let",_⟩::_ => hint ts
  | _ => declared ts

def atom : Tokens → Option (Atom × Tokens)
  | ⟨.number n,_⟩::t => some (.number n,t)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ⟨.word "Symbol",_⟩::⟨.dot,_⟩::⟨.word "toPrimitive",_⟩::t => some (.symbol,t)
  | t => do
    let (b,t) ← booleanToken t
    pure (.boolean b,t)

def rhs : Tokens → Option (Return × Tokens)
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.plain,t)
  | ⟨.word "new",_⟩::⟨.word "Number",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (.number,t)
  | ⟨.word "new",_⟩::⟨.word "String",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (.string,t)
  | t => do
    let (a,t) ← atom t
    pure (.literal a,t)

def query (body : Body) (ts : Tokens) : Option (Query × Tokens) := do
  let name := match body with | .hint _ => "obj" | _ => "y"
  match ts with
  | ⟨.word x,_⟩::⟨.word "==",_⟩::t =>
    if x = name then
      let (a,t) ← atom t
      pure (⟨true,a⟩,t)
    else
      let (a,t) ← atom ts
      pure (⟨false,a⟩,← take [.word "==",.word name] t)
  | _ =>
    let (a,t) ← atom ts
    pure (⟨false,a⟩,← take [.word "==",.word name] t)

def endSame : Tokens → Option Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::t => take [.rp,.semi] t
  | t => take [.rp,.semi] t

def same (body : Body) (t : Tokens) : Option (Command × Tokens) := do
  match body,t with
  | .record,⟨.word "callCount",_⟩::⟨.comma,_⟩::t
  | .hint _,⟨.word "count",_⟩::⟨.comma,_⟩::t =>
    let (n,t) ← numberToken t
    pure (.examine (.count n),← endSame t)
  | .record,⟨.word "thisVal",_⟩::t =>
    pure (.examine .receiver,← endSame (← take [.comma,.word "y"] t))
  | .record,⟨.word "args",_⟩::⟨.dot,_⟩::t =>
    let (n,t) ← numberToken (← take [.word "length",.comma] t)
    pure (.examine (.length n),← endSame t)
  | .record,⟨.word "args",_⟩::⟨.lb,_⟩::t =>
    let (s,t) ← textToken (← take [.number 0,.rb,.comma] t)
    pure (.examine (.first s),← endSame t)
  | _,_ =>
    let (q,t) ← query body t
    let (b,t) ← booleanToken (← take [.comma] t)
    pure (.query q (.normal b),← endSame t)

def abrupt (body : Body) (t : Tokens) : Option (Command × Tokens) := do
  let ⟨.word cls,_⟩::t := t | none
  let e ← match cls with
    | "TypeError" => some Expect.typeError
    | "Test262Error" => some Expect.testError
    | _ => none
  let (q,t) ← query body (← take [.comma,.word "function",.lp,.rp,.lc] t)
  pure (.query q e,← take [.semi,.rc,.rp,.semi] t)

def command (body : Body) : Tokens → Option (Command × Tokens)
  | ⟨.word "retVal",_⟩::⟨.eq,_⟩::t => do
    let .relay := body | none
    let (value,t) ← rhs t
    pure (.ret value,← take [.semi] t)
  | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "throws",_⟩::⟨.lp,_⟩::t => do
    match body with
    | .hint _ | .record => none
    | _ => abrupt body t
  | ⟨.word "assert",_⟩::⟨.dot,_⟩::⟨.word "sameValue",_⟩::⟨.lp,_⟩::t => same body t
  | t => do
    let .record := body | none
    let (q,t) ← query body t
    pure (.query q .ignore,← take [.semi] t)

def commands (body : Body) : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | fuel+1,t => do
    let (head,t) ← command body t
    pure (head::(← commands body fuel t))

end Read

def parse (t : Tokens) : Option Program := do
  let (body,t) ← Read.setup t
  pure ⟨body,← Read.commands body 32 t⟩

end JsProof.Test262.EqualityHook
