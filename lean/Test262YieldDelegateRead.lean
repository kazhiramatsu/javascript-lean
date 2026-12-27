import Test262YieldDelegateSyntax

/-!
A complete token reader for literal keys, descriptor getters, ordinary callbacks and their local effects. A restricted return or throw without an operand on the same line is never an implicit value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldDelegate
open Values Objects

namespace Read

def eat : List Kind → Tokens → Option Tokens
  | [],ts => some ts
  | k :: ks,t :: ts => if k == t.lexeme then eat ks ts else none
  | _,_ => none

def name : Reader String
  | ⟨.word x,_⟩ :: ts => if Realm.scriptIdentifier x then some (x,ts) else none
  | _ => none

def primitive : Reader Datum
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.word "true",_⟩ :: ts => some (.flag true,ts)
  | ⟨.word "false",_⟩ :: ts => some (.flag false,ts)
  | ⟨.number n,_⟩ :: ts => some (.number (.ofNat n),ts)
  | ⟨.minus,_⟩ :: ⟨.number n,_⟩ :: ts => some (.number (Number.ofNat n).negate,ts)
  | ⟨.str s,_⟩ :: ts => some (.text s,ts)
  | _ => none

def atom (ts : Tokens) : Option (Atom × Tokens) := do
  if let some (v,ts) := primitive ts then return (.value v,ts)
  let (x,ts) ← name ts
  return (.name x,ts)

def rhs : Reader Rhs
  | ⟨.word "this",_⟩ :: ts => some (.receiver,ts)
  | ⟨.word "arguments",_⟩ :: ts => some (.args,ts)
  | ts => do
    let (v,ts) ← atom ts
    return (.atom v,ts)

def effect (ts : Tokens) : Option (Effect × Tokens) := do
  let (x,ts) ← name ts
  if let some rest := eat [.addEq,.number 1,.semi] ts then return (.count x,rest)
  let (v,ts) ← rhs (← eat [.eq] ts)
  return (.assign x v,← eat [.semi] ts)

def effects : Nat → Reader (List Effect)
  | 0,_ => none
  | n+1,ts => do
    if let some (e,tail) := effect ts then
      let (es,rest) ← effects n tail
      return (e :: es,rest)
    return ([],ts)

def method : Reader Method
  | ⟨.word "next",_⟩ :: ts => some (.next,ts)
  | ⟨.word "throw",_⟩ :: ts => some (.raise,ts)
  | ⟨.word "return",_⟩ :: ts => some (.leave,ts)
  | _ => none

def field : Reader Field
  | ⟨.word "done",_⟩ :: ts => some (.done,ts)
  | ⟨.word "value",_⟩ :: ts => some (.value,ts)
  | ts => do
    let (m,ts) ← method ts
    return (m.field,ts)

def symbol : List Kind := [.word "Symbol",.dot,.word "iterator"]

def property : Reader Field
  | ⟨.str s,_⟩ :: ts => do
    if s == units "done" then return (.done,ts)
    if s == units "value" then return (.value,ts)
    if s == units "next" then return (.next,ts)
    if s == units "throw" then return (.raise,ts)
    if s == units "return" then return (.leave,ts)
    none
  | ts => do return (.iterator,← eat symbol ts)

def entry (ts : Tokens) : Option ((Field × Atom) × Tokens) := do
  let (k,ts) ← field ts
  guard (k == .done || k == .value)
  let (v,ts) ← atom (← eat [.colon] ts)
  return ((k,v),ts)

def separated (read : Reader α) (endMark : Kind) : Nat → Reader (List α)
  | 0,_ => none
  | n+1,ts => do
    if let some rest := eat [endMark] ts then return ([],rest)
    let (item,ts) ← read ts
    if let some rest := eat [endMark] ts then return ([item],rest)
    let (items,tail) ← separated read endMark n (← eat [.comma] ts)
    return (item :: items,tail)

def distinct [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && distinct xs

def fields (ts : Tokens) : Option (Fields × Tokens) := do
  let (vs,ts) ← separated entry .rc 3 (← eat [.lc] ts)
  guard (distinct (vs.map Prod.fst))
  return (vs,ts)

def sameLine (ts : Tokens) : Bool := ts.head?.any fun t => !t.line

def ending (ts : Tokens) : Option (End × Tokens) := do
  if let some tail := eat [.rc] ts then return (.empty,tail)
  if let some tail := eat [.word "throw"] ts then
    guard (sameLine tail)
    let (r,tail) ← atom tail
    return (.thrown r,← eat [.semi,.rc] tail)
  if let some tail := eat [.word "return"] ts then
    guard (sameLine tail)
    if let some (vs,tail) := fields tail then
      return (.fields vs,← eat [.semi,.rc] tail)
    let (r,tail) ← atom tail
    return (.returned r,← eat [.semi,.rc] tail)
  let (x,ts) ← name (← eat [.word "var"] ts)
  let (collection,ts) ← name (← eat [.eq] ts)
  let (counter,ts) ← name (← eat [.lb] ts)
  guard (distinct [x,collection,counter])
  let ts ← eat [.rb,.semi,.word counter,.addEq,.number 1,.semi,.word "return"] ts
  guard (sameLine ts)
  return (.indexed collection counter x,← eat [.word x,.semi,.rc] ts)

def callback (getter : Bool) (ts : Tokens) : Option (Code × Tokens) := do
  let ts ← eat [.lp] ts
  let (parameter,ts) := match name ts with
    | some (x,tail) => (some x,tail)
    | none => (none,ts)
  guard (!getter || parameter.isNone)
  let (es,ts) ← effects 17 (← eat [.rp,.lc] ts)
  let (result,ts) ← ending ts
  if let .indexed _ _ x := result then guard (es.isEmpty && parameter != some x)
  return (⟨parameter,es,result⟩,ts)

def member (ts : Tokens) : Option (Member × Tokens) := do
  if let some ts := eat [.word "get"] ts then
    let (k,ts) ← field ts
    let (b,ts) ← callback true ts
    return (.getter k b,ts)
  let (k,ts) ← field ts
  let ts ← eat [.colon] ts
  if let some ts := eat [.word "function"] ts then
    let (b,ts) ← callback false ts
    return (.method k b,ts)
  let (a,ts) ← atom ts
  return (.data k a,ts)

def literal (ts : Tokens) : Option (Literal × Tokens) := do
  let (ms,ts) ← separated member .rc 6 (← eat [.lc] ts)
  guard (distinct (ms.map Member.key))
  return (ms,ts)

def factory (ts : Tokens) : Option (Factory × Tokens) := do
  let ts ← eat [.word "function",.lp,.rp,.lc] ts
  if let some ts := eat [.word "throw"] ts then
    guard (sameLine ts)
    let (x,ts) ← atom ts
    return (.throws x,← eat [.semi,.rc] ts)
  let ts ← eat [.word "return"] ts
  guard (sameLine ts)
  if let some (ms,ts) := literal ts then
    return (.literal ms,← eat [.semi,.rc] ts)
  let (x,ts) ← atom ts
  return (.returns x,← eat [.semi,.rc] ts)

def define : List Kind := [.word "Object",.dot,.word "defineProperty",.lp]

def getter (ts : Tokens) : Option ((Field × Code) × Tokens) := do
  let (k,ts) ← property (← eat [.comma] ts)
  let (b,ts) ← callback false (← eat [.comma,.lc,.word "get",.colon,.word "function"] ts)
  return ((k,b),← eat [.rc,.rp] ts)

end Read
end JsProof.Test262.YieldDelegate
