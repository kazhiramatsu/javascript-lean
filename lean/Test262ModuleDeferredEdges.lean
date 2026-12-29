import Test262ModuleDeferredGraph

/-!
Module headers use the shared strict lexer. An omitted semicolon after a
bare specifier is accepted here only at a line terminator before a new
statement. The attribute form has an empty attribute list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleDeferredGraph.Read
open Values
open JsProof.Test262.Runtime (Lexeme Tokens)
open ModuleAsync (Reader)
open ModuleAsync.Read (take)
open ModuleDeferred.Read (log)
open ModuleLive.Parse (literal)

def localName (x : String) : Bool :=
  ModuleLive.Parse.allowed x && !["globalThis","Promise","Symbol","$DONE"].contains x

def suffix : Tokens → Option Tokens
  | ⟨.semi,_⟩ :: ts => some ts
  | ts => take [.word "with",.lc,.rc,.semi] ts

def edge : Reader Edge := fun ts => do
  if let ⟨.str raw,_⟩ :: t@⟨.word "globalThis",true⟩ :: tail := ts then
    let s ← Modules.Parse.ascii raw
    guard (Modules.fileFormat s == some .javascript)
    return (.eager s,t::tail)
  let ([.request r kind],rest) ← Modules.Parse.imports ts | none
  guard (r.format == .javascript)
  match kind with
  | .effect =>
    let ⟨.str _,_⟩ :: t := ts | none
    guard (suffix t == some rest && !r.deferred)
    return (.eager r.name,rest)
  | .namespaceObject x =>
    let ⟨.str _,_⟩ :: t ← take [.word "defer",.star,.word "as",.word x,.word "from"] ts | none
    guard (r.deferred && localName x && suffix t == some rest)
    return (.deferred r.name x,rest)
  | .named ext x =>
    let ⟨.str _,_⟩ :: t ← take [.lc,.word ext,.rc,.word "from"] ts | none
    guard (!r.deferred && localName x && ext == x && suffix t == some rest)
    return (.named r.name ext x,rest)

def edges : Nat → Reader (List Edge)
  | 0, _ => none
  | fuel+1, ⟨.word "import",_⟩ :: ts => do
    let (x,t) ← edge ts
    let (xs,t) ← edges fuel t
    return (x::xs,t)
  | _+1, ts => some ([],ts)

def push : Reader Datum := fun ts => do
  let (n,t) ← literal (← take (log ++ [.dot,.word "push",.lp]) ts)
  return (n,← take [.rp,.semi] t)

def body (ts : Tokens) : Option Body := do
  if let some () := ModuleDeferred.Read.setup ts then return .setup
  if let some t := take [.word "export",.word "default"] ts then
    let (n,t) ← literal t
    let [] ← take [.semi] t | none
    return .publish "default" n none
  let (x,t) ← push ts
  if t.isEmpty then return .append x
  if let some u := take [.word "await",.word "Promise",.dot,.word "resolve",.lp,.number 0,.rp,.semi] t then
    let (y,[]) ← push u | none
    return .suspend x y
  if let some (⟨.word name,_⟩ :: u) := take [.word "export",.word "let"] t then
    guard (localName name)
    let (v,u) ← literal (← take [.eq] u)
    let [] ← take [.semi] u | none
    return .publish name v (some x)
  let ⟨.word name,_⟩ :: u ← take [.word "export",.lc] t | none
  guard (localName name)
  let [] ← take [.rc,.semi] u | none
  return .forward name x

def dependency (ts : Tokens) : Option Dependency := do
  let (es,t) ← edges (ts.length+1) ts
  guard (es.all fun e => match e with | .named .. => false | _ => true)
  let b ← body t
  if let .forward name _ := b then
    guard (es.any fun e => match e with | .deferred _ x => x == name | _ => false)
  return ⟨es,b⟩

end JsProof.Test262.ModuleDeferredGraph.Read
