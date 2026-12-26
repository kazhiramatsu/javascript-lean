
import Test262Arrow
import Test262AsyncSyntax

/-!
Read a closed script in one realm with intact intrinsics and Test262
helpers. Restrict outer bindings to fresh lowercase names. Reject unknown
references and shadowing, including executor names and callback arguments.
The Arrow lexer uses .gt for assignment and .question for the complete
arrow. It rejects both source punctuation characters and checks the
line-terminator restriction before =>. No other reading of them is used.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Async
open Values

abbrev Tokens := Arrow.Tokens
abbrev lexAll := Arrow.lexAll
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

structure Scope where
  vars : List String := []
  functions : List (String × Body) := []
  arg : Option String := none

def Scope.fresh (s : Scope) (name : String) : Bool :=
  identifier name && (bytes name).head?.any (fun c => 'a' ≤ c && c ≤ 'z') &&
  !["assert","async","undefined","print","console","globalThis"].contains name &&
  !s.vars.contains name && !s.functions.any (fun p => p.1 == name) && s.arg != some name

def terminator : Tokens → Option Tokens
  | ⟨.semi,_,_⟩ :: rest => some rest
  | ts@(⟨.rc,_,_⟩ :: _) => some ts
  | [] => some []
  | _ => none

def closes : Tokens → Option Tokens
  | ⟨.rp,_,_⟩ :: rest => some rest
  | _ => none

def sameLine (ts : Tokens) : Bool := ts.head?.any (fun t => !t.line)

private def message : Tokens → Option Tokens
  | ⟨.comma,_,_⟩ :: ⟨.text _,_,_⟩ :: ts => closes ts
  | ts => closes ts

def expr (s : Scope) : Reader Expr
  | ⟨.text u,_,_⟩ :: ts => some (.lit (.text u),ts)
  | ⟨.decimal n,_,_⟩ :: ts => do
    guard (n ≤ 9007199254740991)
    return (.lit (.number (Number.ofNat n)),ts)
  | ⟨.sign neg,_,_⟩ :: ⟨.decimal n,_,_⟩ :: ts => do
    guard (n ≤ 9007199254740991)
    return (.lit (Literal.number neg n).value,ts)
  | ⟨.bigint z,_,_⟩ :: ts => some (.lit (.big z),ts)
  | ⟨.word "undefined",_,_⟩ :: ts => some (.lit .undef,ts)
  | ⟨.word "null",_,_⟩ :: ts => some (.lit .null,ts)
  | ⟨.word "true",_,_⟩ :: ts => some (.lit (.flag true),ts)
  | ⟨.word "false",_,_⟩ :: ts => some (.lit (.flag false),ts)
  | ⟨.word "NaN",_,_⟩ :: ts => some (.lit (.number .nan),ts)
  | ⟨.word "new",_,_⟩ :: ⟨.word "Test262Error",_,_⟩ :: ⟨.lp,_,_⟩ :: ts => do
    let rest ← match ts with
      | ⟨.text _,_,_⟩ :: tail => closes tail
      | _ => closes ts
    return (.testError,rest)
  | ⟨.lc,_,_⟩ :: ⟨.rc,_,_⟩ :: ts
  | ⟨.lc,_,_⟩ :: ⟨.word "then",_,_⟩ :: ⟨.colon,_,_⟩ ::
      ⟨.word "null",_,_⟩ :: ⟨.rc,_,_⟩ :: ts => some (.newObject,ts)
  | ⟨.word name,_,_⟩ :: ts => do
    if s.arg == some name then return (.localArg,ts)
    guard (s.vars.contains name)
    return (.read name,ts)
  | _ => none

def argument (s : Scope) : Reader Expr
  | ⟨.rp,_,_⟩ :: ts => some (.lit .undef,ts)
  | ts => do
    let (x,rest) ← expr s ts
    return (x,← closes rest)

def effect (s : Scope) : Reader Effect
  | ⟨.word "$DONE",_,_⟩ :: ⟨.lp,_,_⟩ :: ts => do
    let (x,rest) ← argument s ts
    return (.report x,← terminator rest)
  | ⟨.word "assert",_,_⟩ :: ⟨.dot,_,_⟩ :: ⟨.word op,_,_⟩ :: ⟨.lp,_,_⟩ :: ts => do
    guard (op == "sameValue" || op == "notSameValue")
    let (x,⟨.comma,_,_⟩ :: tail) ← expr s ts | none
    let (y,rest) ← expr s tail
    return (.check (op == "sameValue") x y,← terminator (← message rest))
  | ⟨.word name,_,_⟩ :: ⟨.gt,_,_⟩ :: ts => do
    guard (s.vars.contains name)
    let (x,rest) ← expr s ts
    return (.assign name x,← terminator rest)
  | _ => none

private def executorParams (s : Scope) : Reader (List String)
  | ⟨.rp,_,_⟩ :: ts => some ([],ts)
  | ⟨.word a,_,_⟩ :: ⟨.rp,_,_⟩ :: ts => do
    guard (s.fresh a)
    return ([a],ts)
  | ⟨.word a,_,_⟩ :: ⟨.comma,_,_⟩ :: ⟨.word b,_,_⟩ :: ⟨.rp,_,_⟩ :: ts => do
    guard (s.fresh a && s.fresh b && a != b)
    return ([a,b],ts)
  | _ => none

private def callResolver (s : Scope) (names : List String) (save : Option String) :
    Reader Executor
  | ⟨.word name,_,_⟩ :: ⟨.lp,_,_⟩ :: ts => do
    guard (names.contains name)
    let (x,tail) ← argument s ts
    return (.call (names.tail.head? == some name) x save,← terminator tail)
  | _ => none

private def executorStep (s : Scope) (names : List String) : Reader Executor
  | ⟨.word "throw",_,_⟩ :: ts => do
    guard (sameLine ts)
    let (x,rest) ← expr s ts
    return (.raise x,← terminator rest)
  | ⟨.word name,_,_⟩ :: ⟨.gt,_,_⟩ :: ts => do
    guard (s.vars.contains name)
    callResolver s names (some name) ts
  | ts => callResolver s names none ts

def blockItems (read : Reader α) : Nat → Reader (List α)
  | 0, _ => none
  | _+1, ⟨.rc,_,_⟩ :: rest => some ([],rest)
  | n+1, ts => do
    let (item,tail) ← read ts
    let (items,rest) ← blockItems read n tail
    return (item :: items,rest)

def promise (s : Scope) : Reader Start
  | ⟨.word "Promise",_,_⟩ :: ⟨.dot,_,_⟩ :: ⟨.word op,_,_⟩ :: ⟨.lp,_,_⟩ :: ts => do
    guard (op == "resolve" || op == "reject")
    let (x,rest) ← argument s ts
    return (if op == "reject" then .reject x else .resolve x,rest)
  | ⟨.word "new",_,_⟩ :: ⟨.word "Promise",_,_⟩ :: ⟨.lp,_,_⟩ ::
      ⟨.word "function",_,_⟩ :: ⟨.lp,_,_⟩ :: ts => do
    let (params,⟨.lc,_,_⟩ :: tail) ← executorParams s ts | none
    let (code,rest) ← blockItems (executorStep s params) (tail.length+1) tail
    return (.construct code,← closes rest)
  | _ => none

def awaited (s : Scope) (mode : Mode) (ts : Tokens) : Option (Instruction × Tokens) := do
  let (source,rest) ← promise s ts <|> (do
    let (x,tail) ← expr s ts
    return (Start.resolve x,tail))
  return (.pause mode source,← terminator rest)

def instruction (s : Scope) (asyncBody : Bool) : Reader Instruction
  | ⟨.word "await",_,_⟩ :: ts => do
    guard asyncBody
    awaited s .discard ts
  | ⟨.word "return",_,_⟩ :: ⟨.semi,_,_⟩ :: ts => some (.exit false (.lit .undef),ts)
  | ⟨.word "return",_,_⟩ :: ⟨.rc,n,b⟩ :: ts => some (.exit false (.lit .undef),⟨.rc,n,b⟩ :: ts)
  | ⟨.word kw,_,_⟩ :: ⟨.word "await",_,false⟩ :: ts => do
    guard (asyncBody && (kw == "return" || kw == "throw"))
    awaited s (if kw == "return" then .ret else .raise) ts
  | ts => do
    if let ⟨.word kw,_,_⟩ :: tail := ts then
      if kw == "return" || kw == "throw" then
        guard (sameLine tail)
        let (x,rest) ← expr s tail
        return (.exit (kw == "throw") x,← terminator rest)
    let (op,rest) ← effect s ts
    return (.effect op,rest)

def body (s : Scope) (asyncBody : Bool) : Reader Body
  | ⟨.lc,_,_⟩ :: ⟨.word "try",_,_⟩ :: ⟨.lc,_,_⟩ :: ts => do
    let (code,⟨.word "finally",_,_⟩ :: ⟨.lc,_,_⟩ :: tail) ←
      blockItems (instruction s asyncBody) (ts.length+1) ts | none
    let (cleanup,⟨.rc,_,_⟩ :: rest) ←
      blockItems (instruction s asyncBody) (tail.length+1) tail | none
    return (⟨code,some cleanup⟩,rest)
  | ⟨.lc,_,_⟩ :: ts => do
    let (code,rest) ← blockItems (instruction s asyncBody) (ts.length+1) ts
    return (⟨code,none⟩,rest)
  | _ => none

end JsProof.Test262.Async
