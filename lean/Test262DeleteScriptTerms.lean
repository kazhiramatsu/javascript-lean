import Test262DeleteScriptSyntax

/-!
Whitelisted fresh names and safe, disjoint property keys keep the
partial intrinsic heap unobservable. In particular undefined, Infinity
and NaN are identifier references, never immediate delete operands.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteScript
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global scope Target ctx)
open Objects.Compound.Property (Expression)
open Objects.Compound.Env (Record)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)

namespace Read
open ProtoRealm.Read (take word)

def writable (x : String) : Bool :=
  ["x","y","z","a","d","obj","ref","bIsFooCalled","result","MyObject","MyObjectVar",
    "MyObjectNotVar","blue","__palette","__color__map","BLUE_STR","BLUE_NUM","YELLOW_STR",
    "YELLOW_NUM"].contains x

def functionName (x : String) := x == "MyFunction" || x == "Palette"
def readable (x : String) := writable x || functionName x || x == "Math" || x == "foo"
def property (k : String) := ["prop","x","y","b","red","green","blue","prototype","E"].contains k

def primitive : Tokens → Option (V × Tokens)
  | ⟨.number n,_⟩::t => some (num n,t)
  | ⟨.word "true",_⟩::t => some (flag true,t)
  | ⟨.word "false",_⟩::t => some (flag false,t)
  | ⟨.word "null",_⟩::t => some (.primitive .null,t)
  | ⟨.str s,_⟩::t => some (.primitive (.text s),t)
  | _ => none

def expected : Tokens → Option (V × Tokens)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | t => primitive t

def fields : Nat → Tokens → Option (List (Key × V) × Tokens)
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (name,t) ← word t
    guard (property name || name == "BLUE_NUM" || name == "YELLOW_STR")
    let (v,t) ← expected (← take [.colon] t)
    if let some t := take [.rc] t then return ([(key name,v)],t)
    let (tail,t) ← fields fuel (← take [.comma] t)
    return ((key name,v)::tail,t)

def index (t : Tokens) : Option (Index × Tokens) := do
  if let some (v,t) := primitive t then return (.fixed v,t)
  let (x,t) ← word t
  guard (writable x)
  return (.binding x,t)

def leaf (t : Tokens) : Option (Expr × Tokens) := do
  if let some t := take [.lc] t then
    let (pairs,t) ← fields (t.length+1) t
    return (.object pairs,t)
  if let some t := take [.word "new"] t then
    let (name,t) ← word t
    guard (functionName name || name == "Object")
    return (.construct name,← take [.lp,.rp] t)
  if let some t := take [.word "foo",.lp,.rp] t then return (.call,t)
  if let some (v,t) := primitive t then
    if let some (⟨.number i,_⟩::rest) := take [.lb] t then
      let .primitive (.text s) := v | none
      guard (i ≤ 4294967294)
      return (.text s i,← take [.rb] rest)
    return (.literal v,t)
  let (name,t) ← word t
  guard (readable name || name == "this")
  if let some t := take [.dot] t then
    let (k,t) ← word t
    guard (property k && (name != "this" || k == "x" || k == "y"))
    return (.member name (.fixed (str k)),t)
  guard (name != "this")
  if let some t := take [.lb] t then
    let (k,t) ← index t
    return (.member name k,← take [.rb] t)
  return (.name name,t)

def unary : Lexeme → Option Operator
  | .word "void" => some .discard
  | .word "typeof" => some .kind
  | .bang => some .negate
  | .word "~" => some .complement
  | .minus => some .minus
  | .plus => some .plus
  | _ => none

def expr : Nat → Tokens → Option (Expr × Tokens)
  | 0,_ | _,[] => none
  | fuel+1,token::rest => do
    if token.lexeme = .word "delete" then
      let (e,t) ← expr fuel rest
      return (.remove e,t)
    if token.lexeme = .lp then
      let (x,t) ← expr fuel rest
      let (y,t) ← expr fuel (← take [.word "||"] t)
      return (.either x y,← take [.rp] t)
    if let some op := unary token.lexeme then
      let (e,t) ← expr fuel rest
      return (.unary op e,t)
    leaf (token::rest)
end Read
end JsProof.Test262.DeleteScript
