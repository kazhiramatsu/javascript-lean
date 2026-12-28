import Test262IteratorTraceClasses

/-!
A source may reference earlier bindings, create a fresh iterator or
form a chain of helper calls. Bare evaluate-and-discard statements
and assert.throws always include at least one call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorTrace
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Phase Request Op Cursor)

open IteratorPlan (Binding)
open Iteration (Record)

namespace Read
open IteratorPlan.Read (optional binding count expect)

def callback : Reader Callback := fun t => do
  if let some t := take [.lp,.rp,.arrow,.lc] t then
    if let some t := take [.rc] t then return (.plain .empty,t)
    let (x,t) := optional increment t
    let (e,t) ← error t
    return (.abrupt x e,← take [.rc] t)
  let (f,t) ← IteratorPlan.Read.arrow t
  if let .sum := f then none
  return (.plain f,t)

def args (m : Method) : Reader Argument := fun t => do
  match m with
  | .drop | .take =>
    let (n,t) ← count t
    return (.limit n,← take [.rp] t)
  | .toArray => return (.empty,← take [.rp] t)
  | _ =>
    let (f,t) ← callback t
    if let some t := take [.comma] t then
      guard (decide (m = .reduce))
      let (v,t) ← datum t
      return (.callback f (some v),← take [.rp] t)
    return (.callback f none,← take [.rp] t)

def call : Reader Call := fun t => do
  let (x,t) ← word (← take [.dot] t)
  let t ← take [.lp] t
  if x == "next" then return (.request .next,← take [.rp] t)
  if x == "return" then return (.request .leave,← take [.rp] t)
  let m ← Method.ofName x
  let (a,t) ← args m t
  return (.invoke m a,t)

def calls : Nat → Reader (List Call)
  | 0 => fun _ => none
  | n+1 => fun t => do
    let some (a,t) := call t | return ([],t)
    let (as,t) ← calls n t
    return (a::as,t)

def source : Reader Source := fun t => do
  if let some t := take [.word "new"] t then
    let (x,t) ← upperClass t
    let t ← take [.lp] t
    if let some t := take [.lb,.decimal 1,.comma,.decimal 2,.rb,.rp] t then
      return (.fresh x true,t)
    return (.fresh x false,← take [.rp] t)
  if let some (d,t) := datum t then return (.constant d,t)
  let (x,t) ← localName t
  return (.localVar x,t)

def expr : Reader Expression := fun t => do
  let (x,t) ← source t
  let (xs,t) ← calls 8 t
  return (⟨x,xs⟩,t)

def invoke : Reader Expression := fun t => do
  let (e,t) ← expr t
  guard (!e.calls.isEmpty)
  return (e,t)

def field : Reader String := fun t => do
  let (x,t) ← word (← take [.dot] t)
  guard (x == "value" || x == "done")
  return (x,t)

def same : Reader Command := fun t => do
  let (x,t) ← localName (← take [.word "assert",.dot,.word "sameValue",.lp] t)
  let (f,t) := optional field t
  let (v,t) ← datum (← take [.comma] t)
  if let some t := take [.comma] t then
    let (_,t) ← text t
    return (.same x f v,← take [.rp,.semi] t)
  return (.same x f v,← take [.rp,.semi] t)

def assign : Reader Command := fun t => do
  let (b,t) := binding t
  let (x,t) ← localName t
  let (e,t) ← expr (← take [.eq] t)
  return (.assign b x e,← take [.semi] t)

def observe : Reader Command := fun t => do
  let ((e,x),t) ← expect invoke t
  return (.observe e x,t)

def command : Reader Command := fun t =>
  declare t <|> generator t <|> same t <|> assign t <|> observe t

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (cmd,t) ← command t
    return cmd :: (← commands n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let cmds ← Read.commands 64 ts
  guard (cmds.any (fun cmd => match cmd with
    | .observe .. | .same .. => true
    | _ => false))
  return ⟨cmds⟩
end JsProof.Test262.IteratorTrace
