import Test262KeyedLikeSyntax

/-!
The body of has is a sequence of guarded Boolean returns and a final
throw. A parameterless body cannot reference v. An unreachable throw
still has to parse completely. Generator and function bodies differ.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedLike
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open CompoundAccess (plain)
open KeyedTable (Binding)
open KeyedCombine (Call)

namespace Read
open KeyedTable.Read (Reader take text number datum word)
open KeyedCombine.Read (flagValue name array)

def one : Reader Datum
  | ⟨.word "v",_,_⟩::⟨.equal true false,_,_⟩::t => datum t
  | _ => none

def values : Nat → Reader (List Datum)
  | 0 => fun _ => none
  | f+1 => fun t => do
    let (v,t) ← one t
    if let ⟨.logical .orOp,_,_⟩::t := t then
      let (vs,t) ← values f t
      return (v::vs,t)
    return ([v],t)

def branch : Reader Branch := fun t => do
  let (xs,t) ← values 16 (← take [.word "if",.lp] t)
  let (yes,t) ← flagValue (← take [.rp,.word "return"] t)
  return (⟨xs,yes⟩,← take [.semi] t)

def thrown (t : Tokens) : Option Tokens := do
  let (_,t) ← text (← take [.word "throw",.word "new",.word "Test262Error",.lp] t)
  take [.rp,.semi,.rc] t

def casesOf : Nat → Reader (List Branch)
  | 0 => fun _ => none
  | f+1 => fun t => do
    if let some t := thrown t then return ([],t)
    let (a,t) ← branch t
    let (bs,t) ← casesOf f t
    return (a::bs,t)

def has (arrow : Bool) : Reader (List Branch) := fun t => do
  let t ← take [.lp] t
  let param := take [.word "v"] t
  let t ← take [.rp] (param.getD t)
  let t ← take (if arrow then [.arrow,.lc] else [.lc]) t
  let (tests,t) ← casesOf 16 t
  guard (param.isSome || tests.isEmpty)
  return (tests,t)

def yielded : Nat → Reader (List Datum)
  | 0 => fun _ => none
  | f+1 => fun t => do
    if let some t := take [.rc] t then return ([],t)
    let (v,t) ← datum (← take [.word "yield"] t)
    let (vs,t) ← yielded f (← take [.semi] t)
    return (v::vs,t)

def getter (generator : Bool) : Reader Keys := fun t => do
  let t ← take [.lp,.rp,.lc] t
  if let some t := thrown t then return (if generator then .failNext else .failCall,t)
  if generator then
    let (vs,t) ← yielded 32 t
    return (.generator vs,t)
  let (vs,t) ← array (← take [.word "return"] t)
  return (.values vs,← take [.dot,.word "values",.lp,.rp,.semi,.rc] t)

def instanceShape : Reader Shape := fun t => do
  let t ← take [.word "new",.word "class",.lc,.word "get",.word "size",.lp,.rp,.lc,.word "return"] t
  let (n,t) ← number t
  let (f,t) ← has false (← take [.semi,.rc,.word "has"] t)
  let (g,t) ← getter true (← take [.word "*",.word "keys"] t)
  return (⟨.instanceOfClass,n,f,g⟩,← take [.rc] t)

def fieldHas : Reader (List Branch) := fun t => do
  if let some t := take [.word "function"] t then return ← has false t
  has true t

def fieldKeys : Reader Keys := fun t => do
  let t ← take [.word "function"] t
  if let some t := take [.word "*",.word "keys"] t then return ← getter true t
  getter false t

def record : Reader Shape := fun t => do
  let (n,t) ← number (← take [.lc,.word "size",.colon] t)
  let (f,t) ← fieldHas (← take [.comma,.word "has",.colon] t)
  let (g,t) ← fieldKeys (← take [.comma,.word "keys",.colon] t)
  let t ← take [.rc] t <|> take [.comma,.rc] t
  return (⟨.object,n,f,g⟩,t)

def arrayShape (x : String) : Reader Shape := fun t => do
  let (vs,t) ← array t
  let (n,t) ← number (← take [.semi,.word x,.dot,.word "size",.eq] t)
  let (f,t) ← fieldHas (← take [.semi,.word x,.dot,.word "has",.eq] t)
  let (g,t) ← fieldKeys (← take [.semi,.word x,.dot,.word "keys",.eq] t)
  return (⟨.array vs,n,f,g⟩,t)

def shape : Reader Cmd := fun t => do
  let (decl,t) ← word t
  guard (decl == "const" || decl == "let")
  let (x,t) ← name t
  let t ← take [.eq] t
  let (v,t) ← instanceShape t <|> record t <|> arrayShape x t
  return (.shape (if decl == "const" then .constant else .mutableVar) x v,← take [.semi] t)

def simple : KeyedCombine.Expr → Bool
  | .localVar _ | .literal _ | .array .. | .construct (.direct _) _ => true
  | _ => false

def select (cmd : KeyedCombine.Cmd) : Option Cmd := do
  match cmd with
  | .bind b x (.combine c) => return .assign b x c
  | .same (.combine c) (.flag yes) => return .check c yes
  | .bind _ _ e | .same e _ => guard (simple e)
  | .identity .. | .belongs _ false _ => pure ()
  | .compare a b => guard (simple a && simple b)
  | _ => none
  return .ordinary cmd

def command : Reader Cmd := fun t => do
  if let some result := shape t then return result
  let (cmd,t) ← KeyedCombine.Read.command t
  return (← select cmd,t)

def commands : Nat → Tokens → Option (List Cmd)
  | _,[] => some []
  | 0,_ => none
  | f+1,t => do
    let (cmd,t) ← command t
    return cmd::(← commands f t)

end Read

def parse (t : Tokens) : Option Program := do
  let xs ← Read.commands 64 t
  guard (xs.any Cmd.creates && xs.any Cmd.calls && xs.any Cmd.observes)
  return ⟨xs⟩
end JsProof.Test262.KeyedLike
