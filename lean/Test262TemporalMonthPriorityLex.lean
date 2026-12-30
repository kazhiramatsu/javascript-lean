import Test262TemporalMonthPriorityRun

/-!
Lex the restricted ternary and comparison operators as non-identifier tokens. The only template substitution is the bound string monthCode inside a forEach callback. Preserve field creation order, shorthand names and Symbol calls.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthPriority
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)
open TemporalISOResolution (Context site keys shape supported Trial initial witness)
open TemporalFieldOrder (Prepared prepares prepared)
open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)
open TemporalLex (take word string family arrow Reader)

abbrev Tokens := TemporalLex.Tokens

def label (scope : Nat) : List Char → Option (Nat × List Char)
  | [] => none
  | '`'::cs => some (scope,cs)
  | '$'::'{'::'m'::'o'::'n'::'t'::'h'::'C'::'o'::'d'::'e'::'}'::cs => label 1 cs
  | c::cs =>
    if c != '\\' && c != '$' && c.toNat >= 32 && c.toNat < 127 then label scope cs else none

def lex : Nat → Bool → List Char → Option Tokens
  | _,_,[] => some []
  | 0,_,_ => none
  | fuel+1,line,'`'::cs => do
    let (scope,t) ← label 0 cs
    return ⟨.js (.word (TemporalInvalid.tag scope)),line⟩ :: (← lex fuel false t)
  | fuel+1,line,c::cs => do
    if let some (n,t) := TemporalInvalid.big c cs then
      return ⟨.big n,line⟩ :: (← lex fuel false t)
    if c == '<' || c == '>' || c == '?' then
      return ⟨.js (.word ("#" ++ String.singleton c)),line⟩ :: (← lex fuel false cs)
    let (p,t) ← Runtime.Lex.read false line c cs
    match p with
    | .space next => lex fuel next t
    | .symbol k => return ⟨.js k,line⟩ :: (← lex fuel false t)

def lexAll (s : String) : JsProof.Result Tokens :=
  match lex (s.utf8ByteSize + 1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported month code assertion token"

namespace Read

def entry (inside : Bool) : Reader Entry := fun ts => do
  let (name,t) ← word ts
  let k ← TemporalTypes.part name
  if inside && name == "monthCode" && (take [.colon] t).isNone then return (.code,t)
  let t ← take [.colon] t
  if k = .year then
    if let some t := take [.word "Symbol",.lp,.rp] t then return (.symbol,t)
  if inside && name == "month" then
    if let some t := take [.word "monthNumber"] t then return (.number,t)
    if let some t := take [.word "clampedMonthNumber"] t then return (.bounded,t)
  let (v,t) ← TemporalTypes.Read.fieldValue t
  return (.constant k v,t)

def fields (inside : Bool) (acc : List Entry) : Nat → Reader (List Entry)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    let (v,t) ← entry inside ts
    if let some t := take [.rc] t then return (v::acc,t)
    fields inside (v::acc) n (← take [.comma] t)

def test (inside : Bool) : Reader (Family × Form) := fun ts => do
  let (expected,t) ← TemporalTypes.Read.start ts
  let (f,t) ← family t
  let (xs,t) ← fields inside [] 12 (← take [.dot,.word "from",.lp,.lc] t)
  let endCall ← take [.rp] t
  return ((f,⟨xs,expected⟩),← TemporalTypes.Read.finish (if inside then 1 else 0) endCall)

end Read

end JsProof.Test262.TemporalMonthPriority
