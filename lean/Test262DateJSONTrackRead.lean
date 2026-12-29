import Test262DateJSONTrackRun
import Test262DateJSONAbruptRead

/-!
Only fresh lexical names and references to earlier declarations are
accepted. All updates are explicit. Line terminators are forbidden
after throw and return. The closing assertion list consumes the script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateJSONTrack
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take word Reader)
open EnumerateOwnFlag (localName text endAssert)
open ArrayLengthRestore (natural same)
open DateJSONAbrupt (introduction method)

abbrev lexAll := DateAppearance.lexAll

structure Names where
  count : String
  receiver : String

def Names.list (n : Names) := [n.count,n.receiver]

structure Locals where
  getter : Option Names
  call : Names
  args : String
  holder : String

def safe (xs : List String) :=
  xs.all (fun x => DateUnbound.safe x && x != "Boolean") && decide xs.Nodup

def pair : Reader Names := fun ts => do
  let (count,t) ← introduction ts
  let (self,t) ← localName (← take [.number 0,.comma] t)
  return (⟨count,self⟩,t)

def result : Reader ResultObject := fun ts => do
  if let some t := take [.lb,.rb] ts then return (.array,t)
  let (b,t) ← word (← take [.word "new",.word "Boolean",.lp] ts)
  guard (b == "true" || b == "false")
  return (.boolean (b == "true"),← take [.rp] t)

def updates (n : Names) (ts : Tokens) := take [.word n.count,.addEq,.number 1,.semi,
  .word n.receiver,.eq,.word "this",.semi] ts

def record (l : Locals) (ts : Tokens) : Option Tokens := do
  take [.word l.args,.eq,.word "arguments",.semi] (← updates l.call ts)

def call (x : String) (t : Tokens) : Option Tokens := do
  take [.dot,.word "call",.lp,.word x,.rp] (← take method t)

def close (t : Tokens) :=
  take [.rc,.semi] ((take [.comma] t).getD t)

def getter (l : Locals) (g : Names) (t : Tokens) : Option Tokens := do
  let t ← take [.lc,.word "get",.word "toISOString",.lp,.rp,.lc] t
  let ⟨.word "function",false⟩::t ← take [.word "return"] (← updates g t) | none
  let t ← record l (← take [.lp,.rp,.lc] t)
  let t ← close (← take [.rc,.semi,.rc] t)
  take [.semi] (← call l.holder t)

def poison : Reader Values.Text := fun ts => do
  let ⟨.word "new",false⟩::t ← take [.word "throw"] ts | none
  let t ← take [.word "Test262Error",.lp] t
  let (s,t) := (text t).getD ([],t)
  return (s,← take [.rp,.semi,.rc] t)

def converted (l : Locals) (obj : ResultObject) (s : Values.Text) :
    Reader Plan := fun t => do
  if let some t := poison t then
    let (fallback,t) := t
    let t ← take [.word l.holder,.lb,.word "Symbol",.dot,.word "toPrimitive",.rb,.eq,
      .word "function",.lp,.rp,.lc] (← close t)
    let ⟨.word digits,false⟩::t ← take [.word "return"] (← record l t) | none
    let n ← FunctionAlias.cents digits
    return (.symbol obj s fallback n,← take [.semi,.rc,.semi] t)
  let ⟨.str value,false⟩::t ← take [.word "return"] (← record l t) | none
  return (.ordinary obj s value,← close (← take [.semi,.rc] t))

def literal (l : Locals) (resultName : String) (obj : ResultObject) :
    Reader Plan := fun t => do
  let ⟨.word v,false⟩::t ← take [.lc,.word "toISOString",.colon,.word "function",
    .lp,.rp,.lc,.word "return"] t | none
  guard (v == resultName)
  let (s,t) ← poison (← take [.semi,.rc,.comma,.word "toString",.colon,
    .word "function",.lp,.rp,.lc] t)
  let (plan,t) ← converted l obj s (← take [.comma,.word "valueOf",.colon,
    .word "function",.lp,.rp,.lc] t)
  let t ← call l.holder (← same t)
  return (plan,← endAssert (← take [.comma,.word resultName] t))

def scriptStart : Reader (Locals × Plan) := fun ts => do
  let (first,t) ← pair ts
  if let some t := take [.semi] t then
    let (second,t) ← pair t
    let (args,t) ← localName (← take [.comma] t)
    let (holder,t) ← introduction (← take [.semi] t)
    guard (safe (first.list ++ second.list ++ [args,holder]))
    let l := Locals.mk (some first) second args holder
    return ((l,.getter),← getter l first t)
  let (args,t) ← localName (← take [.comma] t)
  let (name,t) ← introduction (← take [.semi] t)
  let (obj,t) ← result t
  let (holder,t) ← introduction (← take [.semi] t)
  guard (safe (first.list ++ [args,name,holder]))
  let l := Locals.mk none first args holder
  let (p,t) ← literal l name obj t
  return ((l,p),t)

def one (l : Locals) : Reader Claim := fun ts => do
  let (x,t) ← word (← same ts)
  if x == l.args then
    if let some t := take [.lb,.number 0,.rb,.comma] t then
      let (s,t) ← text t
      return (.first s,← endAssert t)
    let (n,t) ← natural (← take [.dot,.word "length",.comma] t)
    return (.length n,← endAssert t)
  let g := l.getter.any (fun names => names.list.contains x)
  let names := if g then l.getter.getD l.call else l.call
  let t ← take [.comma] t
  if x == names.count then
    let (n,t) ← natural t
    return (.count g n,← endAssert t)
  guard (x == names.receiver)
  return (.context g,← endAssert (← take [.word l.holder] t))

def assertions (l : Locals) : Nat → Tokens → Option (List Claim)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (v,t) ← one l t
    return v::(← assertions l n t)

def parse (ts : Tokens) : Option Program := do
  let ((locals,p),t) ← scriptStart ts
  let observations ← assertions locals 12 t
  guard (!observations.isEmpty)
  return ⟨p,observations⟩

end JsProof.Test262.DateJSONTrack
