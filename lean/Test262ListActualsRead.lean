import Test262ListActualsRun
import Test262StringPairRead

/-!
A call expression uses literal arguments, including arrays of elisions. Require both the function and the unreachable diagnostic call to parse, with matching lists. Preserve restricted line boundaries and the complete loop header.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ListActuals
open Values (Text Number)
open GeneratorMeta (V key ascii num str flag unpack repack)
open Objects (ObjectId Object Descriptor)
open Objects.Assign (indexKey lengthKey)
open Objects.Arrays (maxLength)
open DescriptorScripts (Store root)
open AnnexProperty (allowed permit)


open AsyncFromSync (take textToken numberToken tight)
abbrev Tokens := Runtime.Tokens

def part (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  match c,cs with
  | '<','!'::_ | '<','='::_ | '<','<'::_ => none
  | '<',_ => some (.symbol (.word "<"),cs)
  | _,_ => StringPair.part line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported list expression token"

theorem scanned (tokens : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned part false (bytes s) ts := by
  rw [lex] at tokens
  split at tokens
  next ok => cases tokens; exact Numeral.Scanner.Stream.sound ok
  next => cases tokens

namespace Parser

def elision : Tokens → Option (Nat × Tokens)
  | ⟨.rb,_⟩::t => some (0,t)
  | ⟨.comma,_⟩::t => do
    let (n,t) ← elision t
    pure (n+1,t)
  | _ => none

def arg : Tokens → Option (Argument × Tokens)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | ⟨.number n,_⟩::t => some (.number n,t)
  | ⟨.lb,_⟩::t => do
    let (n,t) ← elision t
    pure (.holes n,t)
  | _ => none

def list : Nat → Tokens → Option (List Argument × Tokens)
  | 0,_ => none
  | fuel+1,t => do
    let (a,t) ← arg t
    match t with
    | ⟨.comma,_⟩::u =>
      let (xs,v) ← list fuel u
      pure (a::xs,v)
    | ⟨.rp,_⟩::u => pure ([a],u)
    | _ => none

def call (ts : Tokens) : Option (List Argument × Tokens) := do
  let ts ← take [.word "__mFunc",.lp] ts
  match ts with
  | ⟨.rp,_⟩::u => pure ([],u)
  | _ => list 32 ts

def body : Tokens → Option (Bool × Tokens)
  | ⟨.word "return",_⟩::t => do
    let t ← take [.word "arguments",.dot,.word "length",.semi] (← tight t)
    pure (false,t)
  | t => do
    let t ← take [.word "var",.word "__accum",.eq,.str [],.semi] t
    let t ← take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi] t
    let t ← take [.word "i",.word "<",.word "arguments",.dot,.word "length",.semi] t
    let t ← take [.increment,.word "i",.rp,.lc,.word "__accum",.addEq] t
    let t ← take [.word "arguments",.lb,.word "i",.rb] t
    let t := match t with | ⟨.semi,_⟩::u => u | _ => t
    let t ← take [.rc,.semi,.word "return"] t
    pure (true,← take [.word "__accum",.semi] (← tight t))

def expected (join : Bool) (t : Tokens) : Option (Expect × Tokens) := do
  if join then
    let (s,u) ← textToken t
    pure (.join s,u)
  else
    let (n,u) ← numberToken t
    pure (.length n,u)

def diagnostic (t : Tokens) (xs : List Argument) : Option Unit := do
  let t ← take [.rp,.lc,.word "throw"] t
  let t ← take [.word "new",.word "Test262Error",.lp] (← tight t)
  let (_,t) ← textToken t
  let (ys,t) ← call (← take [.plus,.lp] t)
  guard (xs = ys)
  let [] ← take [.rp,.rp,.semi,.rc] t | none
  pure ()

end Parser

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "function",.word "__mFunc",.lp,.rp,.lc] ts
  let (join,t) ← Parser.body t
  let (xs,t) ← Parser.call (← take [.rc,.semi,.word "if",.lp] t)
  let (e,t) ← Parser.expected join (← take [.word "!=="] t)
  Parser.diagnostic t xs
  pure ⟨xs,e⟩

end JsProof.Test262.ListActuals
