import Test262RegExpReferencesTerms

/-! The complete source must consist of closed rows, with at most one
binding pattern whose lexical declarations are read in source order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpReferences
open Objects
open Values (Text Datum)
open StringScripts (World)
open RegExpMeasured (evaluate Evaluated evaluated)
open PrimitiveHome (key)

open TypedArrayBrands (Tokens Reader)
open RegExpMeasured (expr)
open RegExpDirectional (endAssert)

def names : Reader (List String)
  | .word k::.rc::t => do
    guard (StringPattern.Parser.safe k)
    return ([k],t)
  | .word k::.comma::t => do
    guard (StringPattern.Parser.safe k)
    let (ns,rest) ← names t
    guard (!ns.contains k)
    return (k::ns,rest)
  | _ => none

def checks : List String → Reader Fields
  | [],ts => some ([],ts)
  | name::ns,.word "assert"::.dot::.word "sameValue"::.lp::.word k::.comma::.text s::t => do
    guard (k == name)
    let (fs,rest) ← checks ns (← endAssert t)
    return ((k,s)::fs,rest)
  | _,_ => none

def row : Reader Row
  | .word "assert"::.dot::.word "compareArray"::.lp::t => do
    let (a,.comma::t) ← operand t | none
    let (e,rest) ← expr t
    return (.equalArrays a e,← finish a rest)
  | .word "assert"::.dot::.word "sameValue"::.lp::.word "null"::.comma::t => do
    let (e,rest) ← expr t
    return (.missing e,← endAssert rest)
  | .word "assert"::.dot::.word "sameValue"::.lp::.word "undefined"::.comma::t => query none t
  | .word "assert"::.dot::.word "sameValue"::.lp::.text s::.comma::t => query (some s) t
  | .word "let"::.lc::t => do
    let (ns,.gt::t) ← names t | none
    let (e,.dot::.word "groups"::.semi::t) ← expr t | none
    let (fs,rest) ← checks ns t
    return (.bind e fs,rest)
  | _ => none

def rows : Nat → Bool → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,seen,t => do
    let (r,rest) ← row t
    let binds := match r with | .bind .. => true | _ => false
    guard (!(seen && binds))
    return r :: (← rows fuel (seen || binds) rest)

def parse (ts : Lex.Tokens) := rows ts.length false (ts.map Lex.Token.kind)
abbrev lexAll := RegExpScan.lexAll

end JsProof.Test262.RegExpReferences
