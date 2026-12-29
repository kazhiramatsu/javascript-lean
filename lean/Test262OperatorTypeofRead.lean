import Test262OperatorTypeofSeries
import Test262NumeralLex

/-!
The only nonstandard token carried through the common runtime stream is the contiguous literal 0n, with a checked trailing boundary. Assignment, shadowing, dynamic parameters or bodies, substituted compiled code and arbitrary calls have no production. Every assertion consumes its exact arguments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorTypeof
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open IntrinsicType (typeOf)
open AnnexProperty (allowed permit)

open AsyncFromSync (take textToken)
abbrev Tokens := Runtime.Tokens

def part (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  match c,cs with
  | '0','n'::tail => do
    guard (!tail.head?.any (fun d => idPart d || d == '\\'))
    pure (.symbol (.word "0n"),tail)
  | _,_ => Runtime.Lex.read false line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported typeof operand token"

namespace Read

def begin := take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof"]

def big : Tokens → Option (Big × Tokens)
  | ⟨.word "0n",_⟩::t => some (.literal 0,t)
  | ⟨.word "BigInt",_⟩::⟨.lp,_⟩::⟨.word "0n",_⟩::⟨.rp,_⟩::t => some (.fromBig 0,t)
  | ⟨.word "BigInt",_⟩::⟨.lp,_⟩::⟨.number n,_⟩::⟨.rp,_⟩::t => some (.fromNumber n,t)
  | _ => none

def constructor : String → Option Constructor
  | "Object" => some .object | "Array" => some .array | "String" => some .string
  | "Boolean" => some .boolean | "Number" => some .number | "Date" => some .date
  | "Error" => some .error | "RegExp" => some .regex | _ => none

def construct : Tokens → Option (Expr × Tokens)
  | ⟨.word "Function",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (.function true,t)
  | ⟨.word "Date",_⟩::⟨.lp,_⟩::⟨.number 0,_⟩::⟨.rp,_⟩::t => some (.construct .date,t)
  | ⟨.word n,_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => do
    guard (n ≠ "Date")
    pure (.construct (← constructor n),t)
  | _ => none

def names := ["Math","Reflect","parseInt","Object","String","Boolean","Number","Date",
  "Error","RegExp","Infinity","NaN","Function","BigInt","Array"]

def expr : Tokens → Option (Expr × Tokens)
  | ⟨.word "new",_⟩::t => construct t
  | ⟨.word "this",_⟩::t => some (.current,t)
  | ⟨.word "null",_⟩::t => some (.direct .null,t)
  | ⟨.word "Date",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (.date,t)
  | ⟨.word "Function",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (.function false,t)
  | ⟨.word "Object",_⟩::⟨.lp,_⟩::t => do
    let (b,t) ← big t
    pure (.big b true,← take [.rp] t)
  | ⟨.word "RegExp",_⟩::⟨.lp,_⟩::t => do
    let t ← take [.str (ascii "0"),.rp,.dot,.word "exec",.lp] t
    let (subject,t) ← textToken t
    pure (.exec subject,← take [.rp] t)
  | ⟨.word "Math",_⟩::⟨.dot,_⟩::⟨.word k,_⟩::t => do
    guard (k = "PI" ∨ k = "exp")
    pure (.name (.field "Math" k),t)
  | ⟨.minus,_⟩::⟨.word "Infinity",_⟩::t => some (.minusInfinity,t)
  | ⟨.str s,_⟩::t => some (.direct (.text s),t)
  | ⟨.number n,_⟩::t => some (.direct (.number (.ofNat n)),t)
  | ts => do
    if let some (b,t) := big ts then pure (.big b false,t)
    else
      let ⟨.word n,_⟩::t := ts | none
      guard (names.contains n)
      pure (.name (.global n),t)

def site (ts : Tokens) : Option (Site × Tokens) := do
  let (e,t) ← expr (← begin ts)
  let (expected,t) ← textToken (← take [.comma] t)
  let (msg,t) ← textToken (← take [.comma] t)
  pure (⟨e,expected,msg⟩,← take [.rp,.semi] t)

def series : Nat → Tokens → Option (List Site)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← site ts
    pure (q::(← series n t))

def target (ts : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.lp] ts
  let (fn,t) ← match t with
    | ⟨.word "function",_⟩::t => do pure (true,← take [.lp,.rp,.lc,.rc] t)
    | _ => do pure (false,← take [.lc,.rc] t)
  pure (fn,← take [.comma,.lc,.rc,.rp] t)

def finish (fn : Bool) (ts : Tokens) : Option (Proxy.Trial × Tokens) := do
  let (expected,t) ← textToken (← take [.comma] ts)
  pure (⟨fn,expected⟩,← take [.rp,.semi] t)

def fresh (ts : Tokens) : Option (Proxy.Trial × Tokens) := do
  let (fn,t) ← target (← take [.word "new",.word "Proxy"] (← begin ts))
  finish fn t

def cancelled (x : String) (ts : Tokens) : Option (Proxy.Trial × Tokens) := do
  let t ← take [.word "const",.word x,.eq,.word "Proxy",.dot,.word "revocable"] ts
  let (fn,t) ← target t
  let t ← take [.semi,.word x,.dot,.word "revoke",.lp,.rp,.semi] t
  finish fn (← take [.word x,.dot,.word "proxy"] (← begin t))

def proxy (ts : Tokens) : Option Program := do
  let (a,t) ← fresh ts
  let (b,t) ← fresh t
  let (c,t) ← cancelled "rp1" t
  let (d,[]) ← cancelled "rp2" t | none
  pure (.proxy ⟨a,b,c,d⟩)

end Read

def parse (ts : Tokens) : Option Program :=
  Read.proxy ts <|> (Read.series 24 ts).map Program.series

end JsProof.Test262.OperatorTypeof
