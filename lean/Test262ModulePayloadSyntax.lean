import Test262ModulePayloadLex

/-!
A single attributed import, followed by the complete set of observations
on the default binding or on its namespace. Every repeated identifier
has to refer to the bound local. The expected data come from the entry
script, while the actual data come from the independent graph input.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModulePayload

inductive Kind where
  | text | bytes
  deriving Repr, DecidableEq

def Kind.attribute : Kind → String
  | .text => "text"
  | .bytes => "bytes"

structure ByteChecks where
  elements : Nat
  size : Nat
  immutable : Bool
  contents : List Nat
  resize : Nat
  deriving Repr

inductive Checks where
  | text (names : Option Nat) (typeName : String)
  | bytes (checks : ByteChecks)
  deriving Repr

structure Entry where
  target : String
  localName : String
  checks : Checks
  deriving Repr

namespace Read
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync (Reader)
open ModuleAsync.Read (take)
open ModuleSourceRealm.Read (same ending)

def bound (ts : Tokens) : Option (String × Tokens) := do
  let (name,t) ← ModuleLive.Parse.binding ts
  guard (!["Array","Object","Uint8Array","ArrayBuffer","eval","arguments","await","yield",
    "let","implements","interface","package","private","protected","public","static"].contains name)
  return (name,t)

def specifier (k : Kind) (ts : Tokens) : Option (String × Tokens) := do
  let ⟨.str units,_⟩ :: t ← take [.word "from"] ts | none
  let target ← Modules.Parse.ascii units
  guard (Modules.relative target)
  let (attrs,⟨.semi,_⟩ :: rest) ← Modules.Parse.attributes t | none
  guard (attrs = [("type",k.attribute)])
  return (target,rest)

def size (term : List Lexeme) : Reader Nat := fun ts => do
  let ⟨.number n,_⟩ :: t ← take (same ++ term ++ [.comma]) ts | none
  return (n,← ending t)

def text (x : String) (ns : Bool) (ts : Tokens) : Option Checks := do
  let (names,t) ← if ns then do
      let (n,t) ← size [.word "Object",.dot,.word "getOwnPropertyNames",.lp,.word x,
        .rp,.dot,.word "length"] ts
      pure (some n,t)
    else pure (none,ts)
  let suffix := if ns then [Lexeme.dot,.word "default"] else []
  let ⟨.str units,_⟩ :: rest ← take (same ++ [.word "typeof",.word x] ++ suffix ++ [.comma]) t | none
  let [] ← ending rest | none
  return .text names (← Modules.Parse.ascii units)

def array : Nat → Reader (List Nat)
  | 0,_ => none
  | _+1,⟨.rb,_⟩ :: t => some ([],t)
  | _+1,⟨.number n,_⟩ :: ⟨.rb,_⟩ :: t => some ([n],t)
  | fuel+1,⟨.number n,_⟩ :: ⟨.comma,_⟩ :: t => do
    let (tail,rest) ← array fuel t
    return (n::tail,rest)
  | _,_ => none

def buffer (x : String) := [Lexeme.word x,.dot,.word "buffer"]

def brand (subject : List Lexeme) (name : String) (ts : Tokens) : Option Tokens :=
  take ([.word "assert",.lp] ++ subject ++ [.word "instanceof",.word name,.rp,.semi]) ts

def failure (x op : String) (ts : Tokens) : Option Tokens :=
  take ([.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word "function",
    .lp,.rp,.lc] ++ buffer x ++ [.dot,.word op,.lp]) ts

def close (ts : Tokens) := take [.rp,.semi,.rc,.rp,.semi] ts

def octets (x : String) (ts : Tokens) : Option Checks := do
  let t ← brand [.word x] "Uint8Array" ts
  let t ← brand (buffer x) "ArrayBuffer" t
  let (elements,t) ← size [.word x,.dot,.word "length"] t
  let (length,t) ← size (buffer x ++ [.dot,.word "byteLength"]) t
  let ⟨.word flag,_⟩ :: t ← take (same ++ buffer x ++ [.dot,.word "immutable",.comma]) t | none
  guard (flag = "true" ∨ flag = "false")
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word "Array",.dot,
    .word "from",.lp,.word x,.rp,.comma,.lb] (← ending t)
  let (values,t) ← array (t.length+1) t
  let ⟨.number n,_⟩ :: t ← failure x "resize" (← ending t) | none
  let [] ← close (← failure x "transfer" (← close t)) | none
  return .bytes ⟨elements,length,flag == "true",values,n⟩

def importer (k : Kind) (ts : Tokens) : Option Entry := do
  let t ← take [.word "import"] ts
  let (ns,t) := match t with
    | ⟨.star,_⟩ :: ⟨.word "as",_⟩ :: tail => (true,tail)
    | _ => (false,t)
  let (x,t) ← bound t
  let (target,t) ← specifier k t
  let checks ← match k with
    | .text => text x ns t
    | .bytes => do guard (!ns); octets x t
  return ⟨target,x,checks⟩

def parse (k : Kind) (src : String) : Option Entry := do
  let raw := bytes src
  importer k (← scan (raw.length+1) true raw)

def Parsed (k : Kind) (src : String) (e : Entry) : Prop :=
  ∃ ts, Scanned true (bytes src) ts ∧ importer k ts = some e

theorem parsed {k src e} (h : parse k src = some e) : Parsed k src e := by
  obtain ⟨ts,ok,h⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨ts,scanned ok,h⟩

end Read
end JsProof.Test262.ModulePayload
