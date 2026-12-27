import Test262ObjectLiteralSyntax
import Test262NumberText

/-!
Parse the supported property names, uncomputed shorthand and accessors.
The lexer restricts decimal keys to exact safe non-negative integers.
Return line terminators are retained even through comments.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLiteral
open Values Objects

namespace Read

def take : List Kind → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.kind then take ks ts else none

def name : Reader String
  | ⟨.word x,_⟩::ts => if bindingName x then some (x,ts) else none
  | _ => none

def text : Reader Text
  | ⟨.str x,_⟩::ts => some (x,ts)
  | _ => none

def primitive : Reader Datum
  | ⟨.str x,_⟩::ts => some (.text x,ts)
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | ⟨.word "undefined",_⟩::ts => some (.undef,ts)
  | ⟨.word "true",_⟩::ts => some (.flag true,ts)
  | ⟨.word "false",_⟩::ts => some (.flag false,ts)
  | ⟨.number n,_⟩::ts => some (.number (.ofNat n),ts)
  | ⟨.minus,_⟩::⟨.number n,_⟩::ts => some (.number (Number.ofNat n).negate,ts)
  | _ => none

def reference (ts : Tokens) : Option (Ref × Tokens) := do
  if let some (v,tail) := primitive ts then return (.value v,tail)
  let (x,tail) ← name ts
  return (.name x,tail)

def source (ts : Tokens) : Option (Source × Tokens) := do
  if let some rest := take [.lc,.rc] ts then return (.object,rest)
  if let some rest := take [.word "function",.lp,.rp,.lc,.rc] ts then return (.anonymous,rest)
  if let some rest := take [.word "Symbol",.lp] ts then
    let (desc,rest) ← text rest
    return (.symbol desc,← take [.rp] rest)
  let (r,rest) ← reference ts
  return (.ref r,rest)

def scalarKey : Reader Text
  | ⟨.str k,_⟩::ts => some (k,ts)
  | ⟨.number n,_⟩::ts => some (NumberText.digits n,ts)
  | _ => none

def key (ts : Tokens) : Option ((Bool × Text) × Tokens) := do
  if let some rest := take [.lb] ts then
    let (k,rest) ← scalarKey rest
    return ((true,k),← take [.rb] rest)
  if let ⟨.word x,_⟩::tail := ts then return ((false,unitCodes x),tail)
  let (k,ts) ← scalarKey ts
  return ((false,k),ts)

def accessBody (arg : Option String) (ts : Tokens) : Option (Body × Tokens) := do
  if let some tail := take [.rc] ts then
    return (⟨arg,false,none,.value .undef⟩,tail)
  let mark := take [.word "return"] ts
  let ts := mark.getD ts
  guard (!mark.isSome || !ts.head?.any Token.line)
  let dest : Option (String × Tokens) := do
    let (x,ts) ← name ts
    return (x,← take [.eq] ts)
  guard (mark.isSome || dest.isSome)
  if let some (x,_) := dest then guard (arg != some x)
  let (rhs,ts) ← reference ((dest.map Prod.snd).getD ts)
  let ts := (take [.semi] ts).getD ts
  return (⟨arg,mark.isSome,dest.map Prod.fst,rhs⟩,← take [.rc] ts)

def accessor (ts : Tokens) : Option (Entry × Tokens) := do
  let ⟨.word kind,_⟩::ts := ts | none
  guard (kind == "get" || kind == "set")
  let ((_,k),ts) ← key ts
  let ts ← take [.lp] ts
  if kind == "get" then
    let (b,tail) ← accessBody none (← take [.rp,.lc] ts)
    return (.accessor k b,tail)
  let (x,ts) ← name ts
  guard (Realm.scriptIdentifier x)
  let (b,tail) ← accessBody (some x) (← take [.rp,.lc] ts)
  return (.accessor k b,tail)

def entry (ts : Tokens) : Option (Entry × Tokens) := do
  if let some result := accessor ts then return result
  let ((computed,k),tail) ← key ts
  if let some rest := take [.colon] tail then
    let (v,rest) ← source rest
    return (.data computed k v,rest)
  let (x,rest) ← name ts
  return (.shorthand x,rest)

def entries : Nat → Reader Literal
  | _,⟨.rc,_⟩::ts => some ([],ts)
  | 0,_ => none
  | n+1,ts => do
    let (p,t::rest) ← entry ts | none
    match t.kind with
    | .rc => return ([p],rest)
    | .comma =>
      let (ps,tail) ← entries n rest
      return (p::ps,tail)
    | _ => none

def literal (ts : Tokens) : Option (Literal × Tokens) := do
  let (items,rest) ← entries 16 (← take [.lc] ts)
  guard (validLiteral items)
  return (items,rest)

def evaluation (ts : Tokens) : Option (Text × Tokens) := do
  let (code,ts) ← text (← take [.word "eval",.lp] ts)
  return (code,← take [.rp] ts)

def inner (ts : Tokens) : Option Inner := do
  if let some rest := take [.lp] ts then
    let (items,tail) ← literal rest
    let [] ← take [.rp,.semi] tail | none
    return ⟨.grouped,items⟩
  let (x,ts) ← name ts
  let (items,ts) ← literal (← take [.eq] ts)
  let [] ← take [.semi] ts | none
  return ⟨.assignment x,items⟩
end Read

def parseInner (source : Text) : Option Inner := do Read.inner (← innerLex source)

theorem inner_source {source result} (ok : parseInner source = some result) :
    source.all (fun n => n < 128) = true ∧ (decoded source).map Char.toNat = source ∧
    ∃ ts, scan (source.length+1) false (decoded source) = some ts ∧ Read.inner ts = some result := by
  rw [parseInner] at ok
  obtain ⟨ts,lexed,read⟩ := Defaults.splitBind ok
  obtain ⟨ascii,units,code⟩ := inner_exact lexed
  exact ⟨ascii,units,ts,code,read⟩
end JsProof.Test262.ObjectLiteral
