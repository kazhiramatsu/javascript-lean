import Test262HarnessSelfRun

/-!
The extra inequality token requires three adjacent source characters.
The standard Script reader tracks line terminators in comments for
throw statements. Process whole calls, including callback arguments
and the optional diagnostic supplied by the test.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessSelf
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack)
open TryCatch (World Action Handler fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,'!'::'='::'='::cs => do
    return ⟨.word "#neq",line⟩ :: (← scan fuel false cs)
  | fuel+1,line,c::cs => do
    let (part,tail) ← JsProof.Test262.Runtime.Lex.read false line c cs
    let ts ← scan fuel part.after tail
    return part.emit line ts

def lex (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs
    | reject "syntax" "unsupported assertion token"
  return ts

abbrev Read (α : Type) := Tokens → Option (α × Tokens)

def path : Read Path
  | ⟨.word "realmGlobal",_⟩::⟨.dot,_⟩::⟨.word "TypeError",_⟩::ts =>
    some (.foreignType,ts)
  | ⟨.word n,_⟩::ts => do
    guard (["MyError","intrinsicTypeError","Error","EvalError","RangeError",
      "ReferenceError","SyntaxError","TypeError","URIError"].contains n)
    return (.localName n,ts)
  | _ => none

def atom : Read Atom
  | ⟨.lc,_⟩::⟨.rc,_⟩::ts => some (.fresh,ts)
  | ⟨.minus,_⟩::⟨.number 0,_⟩::ts => some (.lit (.number .negZero),ts)
  | ⟨.number n,_⟩::ts => do
    guard (n == 0 || n == 1 || n == 3)
    return (.lit (.number (.ofNat n)),ts)
  | ⟨.str s,_⟩::ts => do
    guard (s == [] || s == [115])
    return (.lit (.text s),ts)
  | ⟨.word "undefined",_⟩::ts => some (.lit .undef,ts)
  | ⟨.word "null",_⟩::ts => some (.lit .null,ts)
  | ⟨.word "false",_⟩::ts => some (.lit (.flag false),ts)
  | ⟨.word "true",_⟩::ts => some (.lit (.flag true),ts)
  | ⟨.word "NaN",_⟩::ts => some (.lit (.number .nan),ts)
  | ⟨.word "obj",_⟩::ts => some (.obj,ts)
  | ⟨.word "asyncFunProto",_⟩::ts => some (.asyncProto,ts)
  | _ => none

def callback : Read Body
  | ⟨.rc,_⟩::ts => some (.empty,ts)
  | ⟨.word "throw",_⟩::ts => do
    let ts ← tight ts
    if let some rest := take [.word "new"] ts then
      let (f,ts) ← path rest
      return (.construct f,← take [.lp,.rp,.semi,.rc] ts)
    let (.lit v,ts) ← atom ts | none
    return (.primitive v,← take [.semi,.rc] ts)
  | _ => none

def arguments (ts : Tokens) : Option (Throws × Tokens) := do
  if let some ts := take [.rp,.semi] ts then return (.noneGiven,ts)
  if let some ts := take [.word "function",.lp,.rp,.lc,.rc,.rp,.semi] ts then
    return (.singleFunction,ts)
  let (ctor,ts) ← path ts
  let ts ← take [.comma] ts
  if let some ts := take [.word "function",.lp,.rp,.lc] ts then
    let (body,ts) ← callback ts
    if let some ts := take [.comma] ts then
      let (message,ts) ← textToken ts
      return (.callback ctor body (some message),← take [.rp,.semi] ts)
    return (.callback ctor body none,← take [.rp,.semi] ts)
  let (v,ts) ← atom ts
  return (.malformed ctor v,← take [.rp,.semi] ts)

def query (ts : Tokens) : Option (Target × Tokens) := do
  if let some ts := take [.word "$DONOTEVALUATE"] ts then return (.sentinel,ts)
  let ts ← take [.word "Test262Error"] ts
  if let some ts := take [.dot,.word "prototype",.dot,.word "toString"] ts then
    return (.stringify,ts)
  if let some ts := take [.dot,.word "thrower"] ts then return (.thrower,ts)
  return (.error,ts)

def call (ts : Tokens) : Option (Call × Tokens) := do
  let ts ← take [.word "assert"] ts
  if let some ts := take [.lp] ts then
    if let some ts := take [.word "typeof"] ts then
      let (target,ts) ← query ts
      return (.functionTest target,← take [.same,.str (ascii "function"),.rp,.semi] ts)
    let (x,ts) ← atom ts
    return (.assertion .truth x (.lit .undef),← take [.rp,.semi] ts)
  if let some ts := take [.dot,.word "throws",.lp] ts then
    let (x,ts) ← arguments ts
    return (.throwsTest x,ts)
  let (op,ts) ← match take [.dot,.word "sameValue",.lp] ts with
    | some ts => some (Operation.same,ts)
    | none => do pure (Operation.different,← take [.dot,.word "notSameValue",.lp] ts)
  let (x,ts) ← atom ts
  let (y,ts) ← atom (← take [.comma] ts)
  return (.assertion op x y,← take [.rp,.semi] ts)

theorem contiguous :
    scan 4 false ['!','=','=', 'x'] = some [⟨.word "#neq",false⟩,⟨.word "x",false⟩] ∧
    scan 6 false ['!',' ','=','='] = none := ⟨rfl,rfl⟩

end JsProof.Test262.HarnessSelf
