import Test262TypedRABLengthSyntax

/-!
The local length name is visible only to destructuring loops or the
statements following Math.floor. The two lists of single-use values
have disjoint bindings and only the latter can use the named offset.
The reader rejects missing observations, bare branches, extra effects
and any tail other than the loop's closing brace.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayInstances (Getter)
open TypedArrayFamily (Visits address)
open Resizable (Block)
open KeyedTable.Read (Reader Atom take word)
open IteratorResize.Read (nat)

namespace Read

def checks (allowOffset : Bool) (localName : Option String) :
    Nat → List Check → Reader (List Check)
  | 0,_,_ => none
  | fuel+1,acc,t => do
    if let some tail := take [.rc] t then
      guard (!acc.isEmpty)
      return (acc.reverse,tail)
    let (c,t) ← check "ta" "ta" allowOffset localName t
    checks allowOffset localName fuel (c::acc) t

def body (fixed allowOffset : Bool) : Reader Body := fun t => do
  let binder : List KeyedTable.Read.Atom :=
    if fixed then [.lb,.word "ta",.comma,.word "length",.rb,.word "of",.word "tas_and_lengths"]
    else [.word "ta",.word "of",.word "tas"]
  let t ← take ([.word "for",.lp,.word "let"] ++ binder ++ [.rp,.lc]) t
  if fixed then
    let (tests,t) ← checks false (some "length") 5 [] t
    return (.simple tests,t)
  if let some tail := take [.word "if",.lp,.word "ta",.dot,.word "BYTES_PER_ELEMENT",
      .word "=="] t then
    let (n,t) ← nat tail
    let (yes,t) ← checks allowOffset none 5 [] (← take [.rp,.lc] t)
    let (no,t) ← checks allowOffset none 5 [] (← take [.word "else",.lc] t)
    return (.branch n yes no,← take [.rc] t)
  if let some tail := take [.word "const",.word "expected_length",.eq,.word "Math",.dot,
      .word "floor",.lp] t then
    let ((n,off),t) ← fraction "ta" allowOffset tail
    let (tests,t) ← checks allowOffset (some "expected_length") 5 [] (← take [.rp,.semi] t)
    return (.floored n off tests,t)
  let (tests,t) ← checks allowOffset none 5 [] t
  return (.simple tests,t)

def next (allowOffset : Bool) : Reader Next := fun t => do
  if let some tail := take [.word "offset",.plus] t then
    guard allowOffset
    let (n,t) ← nat tail
    return (.plusOffset n,t)
  let (n,t) ← nat t
  return (.bytes n,t)

def updates (fixed off : Bool) : Nat → List Round → Tokens → Option (List Round)
  | _,acc,[] => some acc.reverse
  | 0,_,_ => none
  | fuel+1,acc,t => do
    let (size,t) ← next off (← take [.word "rab",.dot,.word "resize",.lp] t)
    let (obs,t) ← body fixed off (← take [.rp,.semi] t)
    updates fixed off fuel (⟨size,obs⟩::acc) t

def variableName (s : String) : List KeyedTable.Read.Atom :=
  [.word "let",.word s,.eq,.lb,.rb,.semi] ++ ctorLoop ++
    (if s = "tas" then [.word s,.dot,.word "push",.lp,.word "new",.word "ctor",.lp,.word "rab"]
     else [.word "const",.word "length",.eq])

def fixed (t : Tokens) : Option Plan := do
  let ((span,_),t) ← fraction "ctor" false (← take (variableName "tas_and_lengths") t)
  let (start,t) ← nat (← take [.semi,.word "tas_and_lengths",.dot,.word "push",.lp,.lb,
    .word "new",.word "ctor",.lp,.word "rab",.comma] t)
  let (first,t) ← body true false (← take [.comma,.word "length",.rp,.comma,
    .word "length",.rb,.rp,.semi,.rc] t)
  return .fixed start span first (← updates true false 16 [] t)

def offset : Reader Nat := fun t => do
  let (n,t) ← nat (← take [.word "const",.word "offset",.eq] t)
  return (n,← take [.semi] t)

def tracking (t : Tokens) : Option Plan := do
  let (start,off,t) ← (do
    if let some (n,tail) := offset t then return (n,true,tail)
    return (0,false,t))
  let parts := if off then [.comma,.word "offset"] else ([] : List KeyedTable.Read.Atom)
  let (first,t) ← body false off (← take (variableName "tas" ++ parts ++ [.rp,.rp,.semi,.rc]) t)
  return .tracking start first (← updates false off 16 [] t)

def args (off : Bool) : Reader (Amount × Option Nat) := fun t => do
  if let some tail := take [.rp] t then return ((.plain 0,none),tail)
  let (a,t) ← amount "ctor" off none (← take [.comma] t)
  if let some tail := take [.rp] t then return ((a,none),tail)
  let (n,t) ← nat (← take [.comma] t)
  return ((a,some n),← take [.rp] t)

def examples (off : Bool) : List String → Reader (List Example)
  | [],t => some ([],t)
  | name::names,t => do
    let ((a,c),t) ← args off (← take [.word "const",.word name,.eq,.word "new",
      .word "ctor",.lp,.word "rab"] t)
    let (test,t) ← check name "ctor" off none (← take [.semi,.word "assert",.dot,
      .word "compareArray",.lp,.word name,.dot,.word "buffer",.comma,.word "rab",.rp,.semi] t)
    let (rest,t) ← examples off names t
    return (⟨a,c,test⟩::rest,t)

def views (t : Tokens) : Option Plan := do
  let (early,t) ← examples false ["ta","empty_ta","ta_with_offset","empty_ta_with_offset",
    "length_tracking_ta"] (← take ctorLoop t)
  let (n,t) ← offset t
  let (late,t) ← examples true ["length_tracking_ta_with_offset",
    "empty_length_tracking_ta_with_offset"] t
  let [] ← take [.rc] t | none
  return .views early n late

def prototypes (t : Tokens) : Option Plan := do
  let (size,t) ← nat (← take [.word "const",.word "ab",.eq,.word "new",.word "ArrayBuffer",.lp] t)
  let (count,t) ← nat (← take ([.rp,.semi] ++ ctorLoop ++ [.word "const",.word "ta_rab",.eq,
    .word "new",.word "ctor",.lp,.word "rab",.comma,.decimal 0,.comma]) t)
  let [] ← take [.rp,.semi,.word "const",.word "ta_ab",.eq,.word "new",.word "ctor",.lp,
    .word "ab",.comma,.decimal 0,.comma,.decimal count,.rp,.semi,.word "assert",.dot,
    .word "sameValue",.lp,.word "ta_ab",.dot,.word "__proto__",.comma,.word "ta_rab",.dot,
    .word "__proto__",.rp,.semi,.rc] t | none
  return .prototypes size count
end Read

def parse (t : Tokens) : Option Program := do
  let (n,t) ← nat (← take [.word "const",.word "rab",.eq,.word "CreateResizableArrayBuffer",.lp] t)
  let (m,t) ← nat (← take [.comma] t)
  let t ← take [.rp,.semi] t
  let p ← Read.fixed t <|> Read.tracking t <|> Read.views t <|> Read.prototypes t
  return ⟨n,m,p⟩
end JsProof.Test262.TypedRABLength
