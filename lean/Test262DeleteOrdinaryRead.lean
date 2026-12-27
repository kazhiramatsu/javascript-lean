import Test262DeleteOrdinarySyntax

/-!
The reader limits names to the modeled fresh globals and intrinsic
slots. A direct eval is separately lexed as one unqualified delete.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteOrdinary
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression)
open Objects.Compound.Env (Record)
open CompoundAccess (constant require_eq)
open AssignmentVariable (global scope ctx)

namespace Read
open ProtoRealm.Read (take word)
open ObjectBox.Read (literal assertionEnd)
open ProxyOrigin.Read (stringKey)

def simple (x : String) := ["x","a","o","foo","d","unresolvable","JSON","NaN"].contains x

def member (x k : String) : Bool :=
  match x with
  | "o" => k == "foo" || k == "x"
  | "a" => k == "x" || k == "length"
  | "Math" => k == "LN2" || k == "E"
  | "JSON" => k == "stringify"
  | "global" => k == "NaN"
  | "unresolvable" => k == "x"
  | _ => false

def reference (t : Tokens) : Option (Ref × Tokens) := do
  let (x,t) ← word t
  if let some t := take [.dot] t then
    let (k,t) ← word t
    guard (member x k)
    return (.member x (str k),t)
  if let some (⟨.number n,_⟩::t) := take [.lb] t then
    guard (x == "a" && n ≤ 4294967294)
    return (.member x (num n),← take [.rb] t)
  guard (simple x)
  return (.name x,t)

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def query (t : Tokens) : Option (Query × Tokens) := do
  if let some t := take [.word "o",.dot,.word "hasOwnProperty",.lp,
      .str (GeneratorMeta.ascii "foo"),.rp] t then
    return (.own,t)
  if let some t := take [.word "Array",.dot,.word "isArray",.lp,.word "a",.rp] t then
    return (.array,t)
  if let some t := take [.word "typeof"] t then
    let (x,t) ← word t
    guard (simple x)
    return (.kind x,t)
  let (ref,t) ← reference t
  return (.read ref,t)

def checks : Nat → Tokens → Option (List (Query × V))
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (q,t) ← query (← same t)
    let (v,t) ← literal (← take [.comma] t)
    return (q,v)::(← checks n (← assertionEnd t))

def evaluated (text : Text) : Option Ref := do
  guard (text.all (fun c => c ≤ 127))
  let .ok tokens := lexAll (String.ofList (text.map Char.ofNat)) | none
  let (.name x,[]) ← reference (← take [.word "delete"] tokens) | none
  return .name x

def stored (t : Tokens) : Option (Ref × Placement × Tokens) := do
  let t ← take [.word "var",.word "d"] t
  if let some t := take [.semi,.word "with",.lp,.word "o",.rp,.lc,.word "d",.eq,
      .word "delete"] t then
    let (.name x,t) ← reference t | none
    return (.name x,.within,← take [.semi,.rc] t)
  if let some t := take [.eq,.word "eval",.lp] t then
    let (.string text,t) ← stringKey t | none
    return (← evaluated text,.eval,← take [.rp,.semi] t)
  let (ref,t) ← reference (← take [.eq,.word "delete"] t)
  return (ref,.store,← take [.semi] t)

def read (t : Tokens) : Option Program := do
  let (init,t) ← setup t
  if let some t := take [.word "assert",.dot,.word "throws",.lp] t then
    let (error,t) ← word t
    guard (error == "TypeError" || error == "ReferenceError")
    let (ref,t) ← reference (← take [.comma,.word "function",.lp,.rp,.lc,.word "delete"] t)
    let [] ← take [.semi,.rc,.rp,.semi] t | none
    return ⟨init,ref,.throws (error == "ReferenceError"),[]⟩
  if let some t := same t then
    let (ref,t) ← reference (← take [.word "delete"] t)
    let (v,t) ← literal (← take [.comma] t)
    return ⟨init,ref,.direct v,← checks 6 (← assertionEnd t)⟩
  let (ref,kind,t) ← stored t
  let observed ← checks 6 t
  guard (!observed.isEmpty)
  return ⟨init,ref,kind,observed⟩
end Read

abbrev parse := Read.read
end JsProof.Test262.DeleteOrdinary
