import Test262IteratorArgumentsSyntax

/-!
Outer requests may carry zero or more primitive arguments. Individual
blocks contain one var initializer and its observations. Concatenating
these blocks preserves their var bindings and operation order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorArguments
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)
open IteratorTrace (localValue setLocal bump dispatch)
open IteratorStream (Env)

namespace Read
open IteratorPlan.Read (endObject)
open KeyedTable.Read (number)

def declaration : Reader Command := fun t => do
  let (x,t) ← counter (← take [.word "var"] t)
  let (v,t) ← number (← take [.eq] t)
  return (.count x v,← take [.semi] t)

def bind : Reader Command := fun t => do
  let t ← take [.word "var",.word "it",.eq,.word "Iterator",.dot,.word "prototype",.dot] t
  let (x,t) ← word t
  let m ← Method.ofName x
  guard m.suspends
  let (obj,t) ← localObject (← take [.dot,.word "call",.lp] t)
  let (arg,t) ← argument m (← take [.comma] t)
  return (.bind ⟨obj,m,arg⟩,← take [.rp,.semi] t)

def call : Reader (Request × List Datum) := fun t => do
  let (x,t) ← word (← take [.word "it",.dot] t)
  let q ← match x with
    | "next" => some Request.next
    | "return" => some Request.leave
    | _ => none
  let (args,t) ← IteratorStream.Read.commaList datum .rp 6 (← take [.lp] t)
  return ((q,args),t)

def observe : Reader Command := fun t => do
  if let some t := checkStart t then
    if let some (x,t) := counter t then
      let (v,t) ← datum (← take [.comma] t)
      return (.same x v,← take [.rp,.semi] t)
    let ((q,args),t) ← call t
    let (v,t) ← datum (← take [.dot,.word "value",.comma] t)
    return (.invoke ⟨q,args,some v⟩,← take [.rp,.semi] t)
  let ((q,args),t) ← call t
  return (.invoke ⟨q,args,none⟩,← take [.semi] t)

def tests : Nat → Reader (List Command)
  | 0 => fun _ => none
  | n+1 => fun t => do
    if let some t := take [.rc] t then return ([],t)
    let (a,t) ← observe t
    let (more,t) ← tests n t
    return (a::more,t)

def command : Reader Command := fun t =>
  declaration t <|> literal t <|> function t <|> bind t <|> observe t

def commands : Nat → Tokens → Option (List Command)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.lc] t then
      let (a,t) ← bind t
      let (more,t) ← tests 14 t
      return a :: (more ++ (← commands n t))
    let (a,t) ← command t
    return a :: (← commands n t)

end Read

def parse (ts : Tokens) : Option Program := do
  let cmds ← Read.commands 36 ts
  guard (cmds.any fun cmd => match cmd with | .invoke _ => true | _ => false)
  return ⟨cmds⟩
end JsProof.Test262.IteratorArguments
