import Test262KeyedValidNaN

/-!
Read an initially empty Map or Set and a single forEach on the
pinned NaNs helper array. The index may occur in labels between string
literal fragments. Asserted keys, values and operation order are checked.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedValid
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace NanInputs
open KeyedTable.Read (take word text)

def label (i : String) (t : Tokens) : Option Tokens := do
  if let some t := take [.rp,.semi] t then return t
  let (_,t) ← text (← take [.comma] t)
  if let some t := take [.rp,.semi] t then return t
  let (_,t) ← text (← take [.plus,.word i,.plus] t)
  take [.rp,.semi] t

def beginCheck (m field : String) (t : Tokens) :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word m,.dot,.word field] t

def previous (m k i b : String) (t : Tokens) : Option Tokens := do
  let t ← beginCheck m "get" t
  label i (← take [.lp,.word k,.rp,.comma,.word b,.word "?",.word i,.minus,.decimal 1,
    .colon,.word "undefined"] t)

def store (c : Container) (m k i : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word m,.dot] t
  match c with
  | .map => take [.word "set",.lp,.word k,.comma,.word i,.rp,.semi] t
  | .set => take [.word "add",.lp,.word k,.rp,.semi] t

def ending (c : Container) (m i : String) (t : Tokens) : Option Tokens := do
  let (field,result) := if c = .map then ("get",i) else ("has","true")
  let t ← beginCheck m field t
  label i (← take [.lp,.word "NaN",.rp,.comma,.word result] t)

def distinct : List String → Bool
  | [] => true
  | x::xs => Realm.available x && !xs.contains x && distinct xs

def parse (t : Tokens) : Option Container := do
  let (m,t) ← word (← take [.word "var"] t)
  let (b,t) ← KeyedTable.Read.kind (← take [.eq,.word "new"] t)
  guard (!b.weak)
  let c := if b = .map then Container.map else .set
  let t ← take [.lp,.rp,.semi,.word "NaNs",.dot,.word "forEach",.lp,.word "function",.lp] t
  let (k,t) ← word t
  let (i,t) ← word (← take [.comma] t)
  let (flag,t) ← word (← take [.rp,.lc,.word "var"] t)
  guard (distinct [m,k,i,flag])
  let ⟨.optional,_,_⟩::t ← take [.eq,.word i] t | none
  let t ← beginCheck m "has" (← take [.decimal 0,.semi] t)
  let t ← label i (← take [.lp,.word k,.rp,.comma,.word flag] t)
  let t ← if c = .map then previous m k i flag t else some t
  let t ← beginCheck m "size" (← store c m k i t)
  let t ← label i (← take [.comma,.decimal 1] t)
  let t ← ending c m i t
  let [] ← take [.rc,.rp,.semi] t | none
  return c

def accept (t : Tokens) := (parse t).isSome

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts c, LexedWith lexAll strict effective ts ∧ parse ts = some c ∧ Checked c

theorem passBoth {src header body : String} {ts : Tokens} {c : Container}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some c)
    (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,c,lexedWith lexAll bind comment lex mode,read,checked c⟩

end NanInputs
end JsProof.Test262.KeyedValid
