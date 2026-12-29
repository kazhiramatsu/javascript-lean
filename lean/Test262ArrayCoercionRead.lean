import Test262ArrayCoercionSyntax

/-!
Read closed success and catch branches. A catch excluding a string is
accepted only if the try body completes successfully. Diagnostic calls
after an unexpectedly successful method are parsed but may never execute.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCoercion
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish)
open Assignments (ascii)
open Assign (lengthKey indexKey)

namespace Read

inductive Frame where
  | direct | attempt | arrow (test : Bool)

def wrapper : Reader Frame := fun t => do
  if let some u := take [.word "try",.lc] t then return (.attempt,u)
  if let some t := take [.word "assert",.dot,.word "throws",.lp] t then
    let (e,t) ← word t
    guard (e == "TypeError" || e == "Test262Error")
    return (.arrow (e == "Test262Error"),← take [.comma,.lp,.rp,.arrow,.lc] t)
  return (.direct,t)

def entry : Reader (Option Datum) := fun t => do
  if let some u := take [.word "obj",.lb,.decimal 0,.rb,.eq] t then
    let (d,u) ← datum u
    return (some d,← take [.semi] u)
  return (none,t)

def caught : Parts := [.rc,.word "catch",.lp,.word "e",.rp,.lc]

def normal (site : Site) (frame : Frame) (t : Tokens) : Option Expect := do
  let t ← take [.comma] t
  if let .item true := site then
    let .direct := frame | none
    let [] ← finish (← take [.word "x",.dot,.word "join",.lp,.rp] t) | none
    return .agrees
  let (v,t) ← datum t
  let t ← finish t
  match frame with
  | .arrow _ => none
  | .direct =>
    guard t.isEmpty
    return .normal v none
  | .attempt =>
    let t ← take [.word "assert",.dot,.word "notSameValue",.lp,.word "e",.comma]
      (← take caught t)
    let (veto,t) ← text t
    let [] ← take [.rc] (← finish t) | none
    return .normal v (some veto)

def caughtError (again : Parts) (t : Tokens) : Option Expect := do
  let (_,t) ← text (← take [.word "throw",.word "new",.word "Test262Error",.lp] t)
  let t ← take [.rp,.rp,.semi] (← take again (← take [.plus,.lp] t))
  let t ← take [.word "e"] (← take same (← take caught t))
  if let some t := take [.comma] t then
    let (s,t) ← text t
    let [] ← take [.rc] (← finish t) | none
    return .raised s
  let t ← take [.word "instanceof",.word "TypeError",.comma,.word "true"] t
  let [] ← take [.rc] (← finish t) | none
  return .typeError true

def goal (frame : Frame) (site : Site) (part : Parts) (t : Tokens) : Option Expect := do
  if let some t := take same t then
    return ← normal site frame (← take part t)
  let .attempt := frame | none
  caughtError part t

def borrow (frame : Frame) (first : Option Datum) (o : Methods) (t : Tokens) : Option Trial := do
  if let some u := take [.word "var"] t then
    let (label,u) ← word u
    let .ends method ← op label | none
    let u ← take [.eq,.word "obj",.dot,.word label,.lp,.rp,.semi] u
    let site := Site.length (.ends method) first
    return ⟨site,o,← goal frame site [.word label] u⟩
  let site := Site.length .join first
  let call : Parts := [.word "obj",.dot,.word "join",.lp,.rp]
  if let .arrow test := frame then
    let [] ← take [.semi,.rc,.rp,.semi] (← take call t) | none
    return ⟨site,o,if test then .sentinel else .typeError false⟩
  return ⟨site,o,← goal frame site call t⟩

def invokeItem (frame : Frame) (one : Bool) (o : Methods) (t : Tokens) : Option Trial := do
  let normal := take same t
  let u := normal.getD t
  let (site,call) ← (do
    if one then
      let (m,_) ← word (← take [.word "x",.dot] u)
      guard (m == "toString" || m == "join")
      return (Site.item (m == "toString"),([.word "x",.dot,.word m,.lp,.rp] : Parts))
    let empty := (take [.lb,.rb] u).isSome
    let receiver : Parts := if empty then [.lb,.rb] else [.word "x"]
    return (Site.separator empty,receiver ++ [.dot,.word "join",.lp,.word "object",.rp]))
  let u ← take call u
  if normal.isSome then
    return ⟨site,o,← Read.normal site frame u⟩
  let u ← take [.semi] u
  match frame with
  | .attempt => return ⟨site,o,← caughtError call u⟩
  | .arrow test =>
    let [] ← take [.rc,.rp,.semi] u | none
    return ⟨site,o,if test then .sentinel else .typeError false⟩
  | .direct => none

def trial (t : Tokens) : Option Trial := do
  let (f,t) ← wrapper t
  if let some t := take (binding "object") t then
    let (o,t) ← methods t
    let t ← terminal t
    if let some u := take construct t then
      return ← invokeItem f true o (← take [.word "object",.rp,.semi] u)
    return ← invokeItem f false o t
  let (first,t) ← entry t
  let (o,t) ← methods (← take [.word "obj",.dot,.word "length",.eq] t)
  borrow f first o (← terminal t)

end Read

def readPiece (s : String) : Option Piece := do
  let .ok t := lexAll s | none
  Read.begin t <|> (Read.trial t).map Piece.test

def collect (m : Mode) : List Piece → Option (List Trial)
  | [] => some []
  | .test t::xs => do
    guard (m.admits t.site)
    return t::(← collect m xs)
  | _ => none

def grouped (xs : List Piece) : Option Program := do
  let (m,trials) := match xs with
    | .start m::ts => (m,ts)
    | _ => (.items,xs)
  guard (!trials.isEmpty)
  return ⟨m,← collect m trials⟩
end JsProof.Test262.ArrayCoercion
