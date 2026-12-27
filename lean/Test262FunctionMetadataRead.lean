import Test262FunctionMetadataSyntax

/-!
The formal grammar here does not evaluate an initializer. Only a numeric
literal can stand to the right of a formal's default. A bare identifier
and a covered expression can supply distinct function names.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.FunctionMetadata
open Values Objects

namespace Read
open Classes.Restricted.Read (take word nat inlineToken eat)

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def quoted : Reader Text
  | ⟨.regular (.str s),_⟩ :: ts => some (s,ts)
  | ⟨.directive,_⟩ :: ts => some (ascii "use strict",ts)
  | _ => none

def name (ts : Tokens) : Option (String × Tokens) := do
  let (x,rest) ← word ts
  guard (Realm.scriptIdentifier x)
  return (x,rest)

def label (ts : Tokens) : Option (Label × Tokens) := do
  if let some rest := eat .lb ts then
    let (x,tail) ← name rest
    return (.computed x,← eat .rb tail)
  if let some (s,tail) := quoted ts then return (.text s,tail)
  let (x,tail) ← word ts
  return (.text (ascii x),tail)

def descriptorKey (ts : Tokens) : Option (Label × Tokens) := do
  if let some (s,tail) := quoted ts then return (.text s,tail)
  let (x,tail) ← name ts
  return (.computed x,tail)

def formal (ts : Tokens) : Option (Formal × Tokens) := do
  let (x,rest) ← name ts
  if let some next := eat .eq rest then
    let (n,tail) ← nat next
    return (⟨x,some (.atom (.constant (.num n)))⟩,tail)
  return (⟨x,none⟩,rest)

def formals : Nat → Reader (List Formal)
  | _,⟨.regular .rp,_⟩::rest => some ([],rest)
  | 0,_ => none
  | fuel+1,ts => do
    let (first,rest) ← formal ts
    if let some tail := eat .rp rest then return ([first],tail)
    let (more,tail) ← formals fuel (← eat .comma rest)
    guard (!(more.any (fun p => p.name == first.name)))
    return (first::more,tail)

def params (ts : Tokens) : Option (List Formal × Tokens) := do
  formals 12 (← eat .lp ts)

def functionExpr (ts : Tokens) : Option (FunctionValue × Tokens) := do
  let ts ← eat (.word "function") ts
  let star := eat .star ts
  let rest := star.getD ts
  let explicit := name rest
  let (ps,tail) ← params ((explicit.map Prod.snd).getD rest)
  let flavor := if star.isSome then Kind.generator else .regular
  return (⟨flavor,explicit.map Prod.fst,ps,true⟩,← take [.lc,.rc] tail)

def arrow (ts : Tokens) : Option (FunctionValue × Tokens) := do
  let (ps,tail) ← if let some (x,tail) := name ts then
      some ([Defaults.Formal.mk x none],tail)
    else params ts
  let rest ← take [.arrow,.lc,.rc] (← inlineToken tail)
  return (⟨.arrow,none,ps,true⟩,rest)

def covered (ts : Tokens) : Option (FunctionValue × Tokens) := do
  let ts ← eat .lp ts
  let comma := take [.number 0,.comma] ts
  let (fn,tail) ← functionExpr (comma.getD ts)
  return ({fn with infer := comma.isNone},← eat .rp tail)

def callable (ts : Tokens) : Option (FunctionValue × Tokens) :=
  functionExpr ts <|> arrow ts <|> covered ts

def simple (ts : Tokens) : Option (FunctionValue × Tokens) := do
  if let some rest := eat (.word "class") ts then
    let explicit := name rest
    let tail ← take [.lc,.rc] ((explicit.map Prod.snd).getD rest)
    return (⟨.classValue,explicit.map Prod.fst,[],true⟩,tail)
  callable ts

def accessor (kind : Role) (ts : Tokens) : Option (Member × Tokens) := do
  let (k,ts) ← label ts
  let ts ← eat .lp ts
  let (ps,ts) ← if kind == .setter then do
    let (p,tail) ← formal ts
    pure ([p],tail)
  else some ([],ts)
  let tail ← take [.rp,.lc,.rc] ts
  return (⟨false,kind,k,⟨.regular,none,ps,true⟩⟩,tail)

def method (inClass : Bool) (ts : Tokens) : Option (Member × Tokens) := do
  if let some tail := eat (.word "get") ts then
    if let some item := accessor .getter tail then return item
  if let some tail := eat (.word "set") ts then
    if let some item := accessor .setter tail then return item
  let star := eat .star ts
  let (k,ts) ← label (star.getD ts)
  if let some tail := eat .colon ts then
    guard (!inClass && star.isNone)
    let (fn,rest) ← simple tail
    return (⟨false,.data,k,fn⟩,rest)
  let (ps,tail) ← params ts
  let flavor := if star.isSome then Kind.generator else .regular
  return (⟨false,.data,k,⟨flavor,none,ps,true⟩⟩,← take [.lc,.rc] tail)

end Read
end JsProof.Test262.FunctionMetadata
