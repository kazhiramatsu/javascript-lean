import Test262ApplyEffectsTerms

/-!
Successful calls in the Script projection. Parse the actual
arguments independently of the subsequent observations. Names in the
outer declarations and in the asserted references must agree. The
arguments binding in the reporting function has no mapped formals.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ApplyEffects
open Objects Objects.FunctionDispatch Objects.FunctionDispatch.Effects
open Objects.Assign (lengthKey indexKey)
open Values (Number Text)

open JsProof.Test262.Runtime (Tokens)

def identity : Stream → Option Program
  | .word "var"::.word "o"::.eq::.lc::.rc::.semi::.word "function"::.word "fn"::.lp::.rp::ts => do
    let .lc::.word "return"::.word "o"::.semi::.rc::.word "var"::.word "result"::.eq::more := ts | none
    let .word "Reflect"::.dot::.word "apply"::.lp::.word "fn"::.comma::xs := more | none
    let (v,.comma::.lb::bs) ← primitive xs | none
    let (args,.rp::.semi::.word "assert"::.dot::.word "sameValue"::.lp::.word "result"::tail)
      ← slots 32 bs | none
    let .comma::.word "o"::rest := tail | none
    let [] ← message rest | none
    return .identity v args
  | _ => none

def position : Reader Position
  | .word "count"::ts => some (.count,ts)
  | .word "results"::.dot::.word "thisArg"::ts => some (.bound,ts)
  | .word "results"::.dot::.word "args"::.dot::.word "length"::ts => some (.size,ts)
  | .word "results"::.dot::.word "args"::.lb::.number i::.rb::ts => some (.argument i,ts)
  | _ => none

def expected : Reader V
  | .word "o"::ts => some (.object receiver,ts)
  | ts => primitive ts

def assertions : Nat → Stream → Option (List Assertion)
  | _,[] => some []
  | n+1,.word "assert"::.dot::.word "sameValue"::.lp::ts => do
    let (pos,.comma::more) ← position ts | none
    let (v,after) ← expected more
    let tail ← message after
    return ⟨pos,v⟩::(← assertions n tail)
  | _,_ => none

def report : Stream → Option Program
  | .word "var"::.word "o"::.eq::.lc::.rc::.semi::.word "var"::.word "count"::.eq::.number 0::.semi::ts => do
    let .word "var"::.word "results"::.comma::.word "args"::.semi::.word "function"::.word "fn"::rest := ts
      | none
    let .lp::.rp::.lc::.word "count"::.increment::.semi::.word "results"::.eq::.lc::ys := rest | none
    let .word "thisArg"::.colon::.word "this"::.comma::.word "args"::.colon::.word "arguments"::zs := ys
      | none
    let .rc::.semi::.rc::.word "Reflect"::.dot::.word "apply"::.lp::.word "fn"::.comma::xs := zs | none
    let .word "o"::.comma::.lb::xs := xs | none
    let (slots,.rp::.semi::tail) ← slots 32 xs | none
    let tests ← assertions 64 tail
    guard (!tests.isEmpty)
    return .report slots tests
  | _ => none

def kind : String → Option Kind
  | "Function" => some .function
  | "Object" => some .object
  | "Number" => some .number
  | "Boolean" => some .boolean
  | _ => none

def oneRest : Reader (String × RestCase)
  | .word "let"::.word x::.eq::.word "new"::.word constructor::.lp::.rp::.semi::ts => do
    guard (["f_unction","object","number","boolean"].contains x)
    let .word "Object"::.dot::.word "defineProperty"::.lp::.word obj::.comma::.str key::.comma::.lc::rest := ts
      | none
    guard (x == obj && key == units "length")
    let .word "get"::.lp::.rp::.lc::.word "return"::.number size::.semi::.rc::.rc::.rp::.semi::more := rest
      | none
    let .word "assert"::.dot::.word "compareArray"::.lp::.word "Reflect"::.dot::.word "apply"::.lp::a := more
      | none
    let .word "fn"::.comma::.word "null"::.comma::.word input::.rp::.comma::.lb::tail := a | none
    guard (x == input)
    let (values,.rp::.semi::after) ← slots 32 tail | none
    let expected ← values.mapM id
    return ((x,⟨← kind constructor,size,expected⟩),after)
  | _ => none

def restCases : Nat → List String → Stream → Option (List RestCase × Nat)
  | 0,_,_ => none
  | n+1,used,ts => do
    if let some count := finalCount ts then return ([],count)
    let ((name,p),tail) ← oneRest ts
    guard (!used.contains name)
    let (rest,count) ← restCases n (name::used) tail
    return (p::rest,count)

def rest : Stream → Option Program
  | .word "let"::.word "count"::.eq::.number 0::.semi::.word "function"::.word "fn"::.lp::ts => do
    let .word "..."::.word "args"::.rp::.lc::.word "count"::.increment::.semi::more := ts | none
    let .word "return"::.word "args"::.semi::.rc::tail := more | none
    let (ps,count) ← restCases 8 [] tail
    guard (!ps.isEmpty)
    return .rest ps count
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  let xs := ts.map Runtime.Token.lexeme
  direct xs <|> rejects xs <|> identity xs <|> report xs <|> rest xs

end JsProof.Test262.ApplyEffects
