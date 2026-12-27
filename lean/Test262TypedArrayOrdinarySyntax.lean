import Test262TypedArrayOrdinaryRun

/-! Lexical roles and property keys. Each Symbol call allocates a fresh
identity. Its description is never read. A loop key denotes the actual
string passed by forEach. Names are registered before use and cannot
shadow a helper, a global or another local binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.TypedArrayOrdinary
open Objects
open Values (Datum Text)
open TypedArrayBrands (Reader Tokens)

abbrev lexAll := TypedArrayResizeScan.lexAll

namespace Parser

structure Scope where
  view : String := ""
  keyName : Option String := none
  vars : List (String × Key) := []

def Scope.names (s : Scope) := s.keyName.toList ++ s.vars.map Prod.fst

def Scope.bind (s : Scope) (name : String) (k : Key) : Scope :=
  {s with vars := (name,k) :: s.vars}

def bind (s : Scope) (ts : Tokens) : Option (Scope × Tokens) := do
  let (name,xs) ← TypedArrayDetach.Parser.declaration ts
  match xs with
  | .word "Symbol" :: .lp :: .text _ :: .rp :: .semi :: rest =>
    return (s.bind name (.symbol s.vars.length),rest)
  | .text data :: .semi :: rest => return (s.bind name (.string data),rest)
  | _ => none

def Scope.lookup (s : Scope) (name : String) : Option Key := do
  let (_,key) ← s.vars.find? (fun entry => entry.1 == name)
  return key

def argument (s : Scope) : Reader Reference
  | .word name :: rest => do
    if s.keyName == some name then return (.formal,rest)
    return (.fixed (← s.lookup name),rest)
  | xs => do
    let (key,rest) ← TypedArrayIndex.Parser.key xs
    return (.fixed key,rest)

def member (s : Scope) : Reader Reference
  | .dot :: .word spelling :: rest =>
    if identifier spelling then some (.fixed (.string (Assignments.ascii spelling)),rest)
    else none
  | .lb :: xs => do
    let (ref,.rb :: rest) ← argument s xs | none
    return (ref,rest)
  | _ => none

def target (s : Scope) : Reader (Bool × Reference)
  | .word "TypedArray" :: .dot :: .word "prototype" :: xs => do
    let (ref,tail) ← member s xs
    return ((true,ref),tail)
  | .word receiver :: xs => do
    guard (receiver == s.view)
    let (ref,tail) ← member s xs
    return ((false,ref),tail)
  | _ => none

def literal (s : Scope) (xs : Tokens) : Option (Datum × Tokens) := do
  let some result := TypedArrayIndex.Parser.literal xs | do
    let .word name :: tail := xs | none
    let .string value ← s.lookup name | none
    return (.text value,tail)
  return result

def assignment (s : Scope) (ts : Tokens) : Option (Action × Tokens) := do
  let ((parent,ref),.gt :: xs) ← target s ts | none
  let (v,.semi :: tail) ← literal s xs | none
  return (.property parent ref (.put v) (.normal (flag true)),tail)

def globals (s : Scope) : Nat → Reader (Scope × List Action)
  | 0,_ => none
  | n+1,.word "TypedArray" :: xs => do
    let (a,xs) ← assignment s (.word "TypedArray" :: xs)
    let ((final,rest),tail) ← globals s n xs
    return ((final,a :: rest),tail)
  | n+1,xs => do
    let some (next,tail) := bind s xs | return ((s,[]),xs)
    globals next n tail

end Parser
end JsProof.Test262.TypedArrayOrdinary
