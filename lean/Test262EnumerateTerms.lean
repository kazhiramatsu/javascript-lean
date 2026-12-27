import Test262EnumerateSyntax

/-!
Read lexical inputs and the small callback bodies. Numeric keys are exact
safe decimal integers. A registry symbol is kept distinct from its text.
The return expression must begin on the same line.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Enumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open ProtoRealm.Read (Reader take name word)
open ProxyOrigin.Read (literal sameLine)

def maxKey := Assign.indexKey 9007199254740991

def registry (ts : Tokens) : Option (Text × Tokens) := do
  let ⟨.str label,_⟩::t ← take [.word "Symbol",.dot,.word "for",.lp] ts | none
  return (label,← take [.rp] t)

def atom (ts : Tokens) : Option (Atom × Tokens) := do
  if let some (v,t) := literal ts then return (.literal v,t)
  if let some (k,t) := registry ts then return (.registry k,t)
  if let some t := take [.word "Math",.dot,.word "PI"] ts then
    return (.literal (.primitive (.number Constants.Positive.pi.value)),t)
  if let some t := take [.word "String",.lp,.word "Number",.dot,.word "MAX_SAFE_INTEGER",.rp] ts then
    return (.literal (str "9007199254740991"),t)
  let (x,t) ← name ts
  return (.localName x,t)

def property : Reader Key
  | ⟨.word x,_⟩::t => some (key x,t)
  | ⟨.str x,_⟩::t => some (.string x,t)
  | ⟨.number n,_⟩::t => some (Assign.indexKey n,t)
  | _ => none

def label : Reader Label
  | ⟨.str x,_⟩::t => some (.plain (.string x),t)
  | ⟨.number n,_⟩::t => some (.plain (Assign.indexKey n),t)
  | t => do
    if let some (sym,t) := registry t then return (.registry sym,t)
    if let some t := take [.word "Number",.dot,.word "MAX_SAFE_INTEGER"] t then
      return (.plain maxKey,t)
    let (x,t) ← name t
    return (.indirect x,t)

def computed (ts : Tokens) : Option (Label × Tokens) := do
  let (k,t) ← label (← take [.lb] ts)
  return (k,← take [.rb] t)

def member (ts : Tokens) : Option (Label × Tokens) := do
  if let some t := take [.dot] ts then
    let (k,t) ← word t
    return (.plain (key k),t)
  computed ts

def effects (ts : Tokens) : Option (Effect × Tokens) := do
  if let some t := take [.word "delete",.word "this",.dot] ts then
    let (k,t) ← word t
    return (.remove (key k),← take [.semi] t)
  if let some t := take [.word "Object",.dot,.word "defineProperty",.lp,
        .word "this",.comma] ts then
    let ⟨.str k,_⟩::t := t | none
    let t ← take [.comma,.lc,.word "enumerable",.colon,.word "false",.rc,.rp,.semi] t
    return (.hide (.string k),t)
  if let some (x,t) := word ts then
    if let some t := take [.dot] t then
      let owner ← if x == "this" then some none else do
        let (name,_) ← name ts
        pure (some name)
      let (k,t) ← word t
      let (v,t) ← literal (← take [.eq] t)
      return (.write owner (key k) v,← take [.semi] t)
  return (.none,ts)

def getter (t : Tokens) : Option (Getter × Tokens) := do
  let t ← take [.lp,.rp,.lc] t
  let (eff,t) ← effects t
  if let some t := take [.rc] t then return (⟨eff,.undef⟩,t)
  let t ← take [.word "return"] t
  sameLine t
  let (v,t) ← literal t
  return (⟨eff,v⟩,← take [.rc] ((take [.semi] t).getD t))

def element (t : Tokens) : Option ((Label × Member) × Tokens) := do
  if let ⟨.word "get",_⟩::⟨.word k,_⟩::tail := t then
    let (body,t) ← getter tail
    return ((.plain (key k),.getter body),t)
  let (k,t) ← match computed t with
    | some pair => some pair
    | none => do
      let (k,t) ← property t
      guard (k ≠ key "__proto__")
      pure (.plain k,t)
  let t ← take [.colon] t
  if let some t := take [.word "function"] t then
    let (_,t) ← getter t
    return ((k,.function),t)
  let (v,t) ← atom t
  return ((k,.data v),t)

def record : Nat → Reader (List (Label × Member))
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rc] t then return ([],t)
    let (entry,t) ← element t
    if let some t := take [.rc] t then return ([entry],t)
    let (rest,t) ← record fuel (← take [.comma] t)
    return (entry::rest,t)

def slots : Nat → Reader (List (Option Atom))
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rb] t then return ([],t)
    if let some t := take [.comma] t then
      let (rest,t) ← slots fuel t
      return (none::rest,t)
    let (a,t) ← atom t
    if let some t := take [.rb] t then return ([some a],t)
    let (rest,t) ← slots fuel (← take [.comma] t)
    return (some a::rest,t)

def input (ts : Tokens) : Option (Input × Tokens) := do
  if let some t := take [.word "Symbol",.lp] ts then
    if let some t := take [.rp] t then return (.symbol,t)
    let (_,t) ← literal t
    return (.symbol,← take [.rp] t)
  if let some t := take [.word "Object",.dot,.word "create",.lp] ts then
    let (proto,t) ← name t
    return (.create proto,← take [.rp] t)
  if let some (⟨.str s,_⟩::t) := take [.word "new",.word "String",.lp] ts then
    return (.string s,← take [.rp] t)
  if let some t := take [.lc] ts then
    let (entries,t) ← record (t.length+1) t
    return (.record entries,t)
  if let some t := take [.lb] ts then
    let (items,t) ← slots (t.length+1) t
    return (.array items,t)
  if let some t := take [.word "new",.word "Object",.lp,.rp] ts then return (.record [],t)
  let (a,t) ← atom ts
  return (.simple a,t)
end Read
end JsProof.Test262.Enumerate
