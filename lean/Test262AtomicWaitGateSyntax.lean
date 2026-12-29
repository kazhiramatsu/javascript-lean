import Test262AtomicWaitGateRun

/-!
The extension of the shared scanner recognizes the contiguous decimal spelling 7.999. The signed argument consumes a separate minus token. Bound names select fixed receivers, conversion methods and exception payloads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWaitGate
open Objects.TypedArrays (Element Fixed Witness)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Target Request Location Fault Read)

open AsyncFromSync (take textToken tight)

def part (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  match c,cs with
  | '7','.'::'9'::'9'::'9'::rest =>
    if rest.head?.any idPart then none else some (.symbol (.word "7.999"),rest)
  | _,_ => AtomicAccess.part line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported Atomics wait token"

theorem scanned (tokens : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned part false (bytes s) ts := by
  rw [lex] at tokens
  split at tokens
  next ok => cases tokens; exact Numeral.Scanner.Stream.sound ok
  next => cases tokens

def announce : Read Bool
  | ⟨.word "assert",_⟩::t => do
    let t ← take [.dot,.word "sameValue",.lp,.word "typeof"] t
    let t ← take [.word "Atomics",.dot,.word "waitAsync",.comma,.str (ascii "function")] t
    let t ← take [.comma,.str (ascii "The value of `typeof Atomics.waitAsync` is \"function\""),.rp,.semi] t
    pure (true,t)
  | t => some (false,t)

def readCount : Read Nat
  | ⟨.star,_⟩::⟨.number n,_⟩::t => if n = 4 ∨ n = 8 then some (n,t) else none
  | t => some (1,t)

def sharedName : Read Bool
  | ⟨.word "SharedArrayBuffer",_⟩::t => some (true,t)
  | ⟨.word "ArrayBuffer",_⟩::t => some (false,t)
  | _ => none

def readLayout : Read Layout
  | ⟨.word "var",_⟩::t => do
    let t ← take [.word "buffer",.eq,.word "new",.word "SharedArrayBuffer",.lp] t
    let t ← take [.number 1024,.rp,.semi,.word "var",.word "i32a",.eq] t
    let t ← take [.word "new",.word "Int32Array",.lp,.word "buffer",.rp,.semi] t
    pure (⟨false,true,256⟩,t)
  | ⟨.word "const",_⟩::⟨.word name,_⟩::t => do
    let big := name == "i64a"
    guard (big || name == "i32a")
    let cls := if big then "BigInt64Array" else "Int32Array"
    let t ← take [.eq,.word "new",.word cls,.lp,.word "new"] t
    let (shared,t) ← sharedName t
    let t ← take [.lp,.word cls,.dot,.word "BYTES_PER_ELEMENT"] t
    let (size,t) ← readCount t
    pure (⟨big,shared,size⟩,← take [.rp,.rp,.semi] t)
  | _ => none

def readThrower (hook : Poison) : Read (Option Text) := fun t => do
  let t ← take [.word hook.name,.eq,.lc] (← AtomicAccess.varConst t)
  let t ← if hook = .primitive then
    take [.lb,.word "Symbol",.dot,.word "toPrimitive",.rb] t
    else take [.word "valueOf"] t
  let t := match t with
    | ⟨.colon,_⟩::⟨.word "function",_⟩::more => more
    | _ => t
  let t ← take [.lp,.rp,.lc,.word "throw"] t
  let t ← take [.word "new",.word "Test262Error",.lp] (← tight t)
  let (message,t) := match t with
    | ⟨.str s,_⟩::more => (some s,more)
    | _ => (none,t)
  pure (message,← take [.rp,.semi,.rc,.rc,.semi] t)

def declarations : Read Declarations := fun t => do
  match t with
  | _::⟨.word "poisoned",_⟩::_ =>
    let (msg,t) ← readThrower .simple t
    let defs := Declarations.single msg.isSome
    guard (msg = Poison.simple.reason defs)
    pure (defs,t)
  | _::⟨.word "poisonedValueOf",_⟩::_ =>
    let (msg,t) ← readThrower .valueOf t
    guard (msg = Poison.valueOf.reason .both)
    let (msg,t) ← readThrower .primitive t
    let defs := if msg = Poison.primitive.reason .both then Declarations.both else .sameMessage
    guard (msg = Poison.primitive.reason defs)
    pure (defs,t)
  | _ => pure (.none,t)

def operand : Read Arg
  | ⟨.number n,_⟩::t => some (.natural n,t)
  | ⟨.word "0n",_⟩::t => some (.bigZero,t)
  | ⟨.minus,_⟩::⟨.number n,_⟩::t => some (.negative n,t)
  | ⟨.minus,_⟩::⟨.word "7.999",_⟩::t => some (.fraction,t)
  | ⟨.minus,_⟩::⟨.word "Infinity",_⟩::t => some (.infinity true,t)
  | ⟨.word "Infinity",_⟩::t => some (.infinity false,t)
  | ⟨.word "poisoned",_⟩::t => some (.trap .simple,t)
  | ⟨.word "poisonedValueOf",_⟩::t => some (.trap .valueOf,t)
  | ⟨.word "poisonedToPrimitive",_⟩::t => some (.trap .primitive,t)
  | ⟨.word "Symbol",_⟩::⟨.lp,_⟩::⟨.rp,_⟩::t => some (.symbol none,t)
  | ⟨.word "Symbol",_⟩::⟨.lp,_⟩::⟨.str s,_⟩::⟨.rp,_⟩::t => some (.symbol (some s),t)
  | _ => none

end JsProof.Test262.AtomicWaitGate
