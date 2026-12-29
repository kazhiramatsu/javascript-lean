import Test262BufferCopyLex

/-!
Parameterize the two array-loop programs by their natural literals. Accept only a complete token match.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferCopy
open JsProof.Test262.Runtime (Tokens Lexeme)

namespace Read
open BufferBrand.Read (txt)

abbrev Parts := List Lexeme

def v (name : String) (rhs : Parts) : Parts :=
  [.word "var",.word name,.eq] ++ rhs ++ [.semi]

def numberList : List Nat → Parts
  | [] => []
  | n :: [] => [.number n]
  | n :: k :: more => [.number n,.comma] ++ numberList (k :: more)

def header (p : Program) : Parts :=
  v "byteLength" [.number p.n] ++
  match p.longer with
  | some ns => v "newLengths" ([.lb] ++ numberList ns ++ [.rb])
  | none => []

def length : Parts := [.word "byteLength"]

def twice : Parts := length ++ [.star,.number 2]

def half : Parts := length ++ [.word "/",.number 2]

def buffer (size : Parts) (maxSize : Parts := []) : Parts :=
  [.word "new",.word "ArrayBuffer",.lp] ++ size ++
    (if maxSize.isEmpty then [] else
      [.comma,.lc,.word "maxByteLength",.colon] ++ maxSize ++ [.rc]) ++ [.rp]

def resize (size maxSize : Parts) : Parts :=
  v "ab" (buffer size maxSize) ++
    [.word "ab",.dot,.word "resize",.lp,.word "byteLength",.rp,.semi,
      .word "return",.word "ab",.semi]

def maker (m : Maker) : Parts :=
  let enable : Parts := if m = .fixed then [] else
    [.word "ArrayBuffer",.dot,.word "prototype",.dot,.word "resize",.both]
  let body : Parts := match m with
    | .fixed => [.word "return"] ++ buffer length ++ [.semi]
    | .resizable => [.word "return"] ++ buffer length twice ++ [.semi]
    | .shrunk => resize twice twice
    | .grown => resize half length
  enable ++ [.word "function",.word m.name,.lp,.rp,.lc] ++ body ++ [.rc]

def makers : Parts :=
  v "sourceMakers" ([.lb] ++ maker .fixed ++ [.comma] ++ maker .resizable ++ [.comma] ++
    maker .shrunk ++ [.comma] ++ maker .grown ++ [.rb])

def loop (index : String) (start bound : Parts) (cmp := "<") : Parts :=
  [.word "for",.lp,.word "var",.word index,.eq] ++ start ++
  [.semi,.word index,.word cmp] ++ bound ++ [.semi,.word index,.increment,.rp]

def atIndex (x index : String) : Parts := [.word x,.lb,.word index,.rb]

def outer : Parts :=
  let fn := atIndex "sourceMakers" "i"
  loop "i" [.number 0] [.word "sourceMakers",.dot,.word "length"] ++
  [.lc,.word "if",.lp,.bang] ++ fn ++ [.rp,.word "continue",.semi] ++
  v "name" (fn ++ [.dot,.word "name"])

def view (x name : String) : Parts :=
  v x [.word "new",.word "Uint8Array",.lp,.word name,.rp]

def inner (large : Bool) : Parts :=
  let call := atIndex "sourceMakers" "i" ++ [.lp,.rp]
  let lengths := if large then
    loop "j" [.number 0] [.word "newLengths",.dot,.word "length"] ++ [.lc] ++
      v "newLength" (atIndex "newLengths" "j")
  else
    loop "j" [.minus,.number 1] length "<=" ++ [.lc] ++
      v "newLength" [.word "j",.word "<",.number 0,.word "?",.word "undefined",.colon,.word "j"]
  lengths ++
  v "label" [.word "name",.plus,txt "(",.plus,.word "byteLength",.plus,
    txt ").transferToImmutable(",.plus,.word "newLength",.plus,txt ")"] ++
  v "source" call ++ view "sourceView" "source"

def writes (large : Bool) : Parts :=
  let inside : Parts := [.word "k",.word "<",.word "byteLength"]
  let datum : Parts := [.word "k",.plus,.number 1]
  let store := atIndex "sourceView" "k" ++ [.eq] ++ datum ++ [.semi]
  if large then
    v "expectDestContents" [.word "new",.word "Array",.lp,.word "newLength",.rp] ++
    loop "k" [.number 0] [.word "newLength"] ++ [.lc,.word "if",.lp] ++
    inside ++ [.rp] ++ store ++
    atIndex "expectDestContents" "k" ++ [.eq] ++ inside ++ [.word "?"] ++ datum ++
    [.colon,.number 0,.semi,.rc]
  else
    loop "k" [.number 0] length ++ store ++
    v "expectDestContents" [.word "sourceView",.dot,.word "slice",.lp,.number 0,.comma,
      .word "newLength",.rp]

def same (name key rhs msg : String) : Parts :=
  [.word "assert",.dot,.word "sameValue",.lp,.word name,.dot,.word key,.comma,.word rhs,
    .comma,.word "label",.plus,txt msg,.rp,.semi]

def asserts (large : Bool) : Parts :=
  let size := if large then "newLength" else "resolvedNewLength"
  v "dest" [.word "source",.dot,.word "transferToImmutable",.lp,.word "newLength",.rp] ++
  same "source" "detached" "true" " source detached" ++
  same "dest" "immutable" "true" " is immutable" ++
  same "dest" "resizable" "false" " is not resizable" ++
  (if large then [] else v size [.word "newLength",.same,.word "undefined",.word "?",
    .word "byteLength",.colon,.word "newLength"]) ++
  same "dest" "byteLength" size " byteLength" ++
  same "dest" "maxByteLength" size " maxByteLength" ++
  view "destView" "dest" ++
  [.word "assert",.dot,.word "compareArray",.lp,.word "destView",.comma,
    .word "expectDestContents",.comma,.word "label",.plus,txt " contents",.rp,.semi]

def terms (p : Program) :=
  header p ++ makers ++ outer ++ inner p.large ++ writes p.large ++ asserts p.large ++ [.rc,.rc]

def lengths : Tokens → Option (List Nat)
  | ⟨.number n,_⟩ :: ⟨.comma,_⟩ :: more => do return n :: (← lengths more)
  | ⟨.number n,_⟩ :: ⟨.rb,_⟩ :: _ => some [n]
  | _ => none

def hint : Tokens → Option Program
  | _ :: _ :: _ :: ⟨.number n,_⟩ :: _ :: _ :: ⟨.word "sourceMakers",_⟩ :: _ =>
    some ⟨n,none⟩
  | _ :: _ :: _ :: ⟨.number n,_⟩ :: _ :: _ :: ⟨.word "newLengths",_⟩ :: _ :: _ :: t => do
    return ⟨n,some (← lengths t)⟩
  | _ => none

end Read

def parse (ts : Tokens) : Option Program := do
  let p ← Read.hint ts
  let [] ← BufferBrand.Read.take false (Read.terms p) ts | none
  return p

theorem parsed {ts p} (ok : parse ts = some p) :
    ts.map Runtime.Token.lexeme = Read.terms p := by
  rw [parse] at ok
  obtain ⟨a,_,b⟩ := GeneratorMeta.unpack ok
  obtain ⟨t,consumed,done⟩ := GeneratorMeta.unpack b
  cases t with
  | cons => cases done
  | nil =>
    have eq : some a = some p := done
    cases eq
    have closed := BufferBrand.Read.consumed consumed
    rw [List.map_nil,List.append_nil] at closed
    exact closed

end JsProof.Test262.BufferCopy
