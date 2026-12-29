import Test262BufferSpeciesRun

/-!
Parse the entire species override, closed function body and assertion sequence.
A line terminator after return would trigger automatic semicolon insertion and is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSpecies
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Slice


open JsProof.Test262.Runtime (Tokens Lexeme)
open BufferSlots.Read (take finish ascii throws family same)
abbrev lex := BufferSlots.lex

namespace Read

def creation (ts : Tokens) : Option (Bool × Nat × Tokens) := do
  let ⟨.word c,_⟩ :: r ← take [.word "var",.word "arrayBuffer",.eq,.word "new"] ts | none
  let s ← family c
  let ⟨.number n,_⟩ :: r ← take [.lp] r | none
  guard (n ≤ 65536)
  return (s,n,← take [.rp,.semi] r)

def call : List Lexeme := [.word "arrayBuffer",.dot,.word "slice",.lp,.rp]

def check (s save : Bool) (ts : Tokens) : Option Expect := do
  if let some [] := throws call ts then return .rejected
  let r ← take ([.word "var",.word "result",.eq] ++ call ++ [.semi]) ts
  if let some (.byteLength _,v,[]) := same "result" s r then return .bytes v
  let r ← take [.word "assert",.dot,.word "sameValue",.lp] r
  if let some t := take [.word "result",.comma,.word "resultBuffer"] r then
    guard save
    let [] ← finish t | none
    return .saved
  let ⟨.word c,_⟩ :: r ← take [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "result",.rp,
    .comma] r | none
  let [] ← finish (← take [.dot,.word "prototype"] r) | none
  return .prototype (← family c)

def lhs : Place → List Lexeme
  | .constructorKey => [.word "arrayBuffer",.dot,.word "constructor",.eq]
  | .speciesKey => [.word "speciesConstructor",.lb,.word "Symbol",.dot,.word "species",.rb,.eq]

def link (ts : Tokens) := take (lhs .constructorKey ++ [.word "speciesConstructor",.semi]) ts

def linked := Action.write .constructorKey (.object 3)

def atom : Tokens → Option (Objects.Value × Tokens)
  | ⟨.word "undefined",_⟩ :: ts => some (.primitive .undef,ts)
  | ⟨.word "null",_⟩ :: ts => some (.primitive .null,ts)
  | ⟨.word "true",_⟩ :: ts => some (.primitive (.flag true),ts)
  | ⟨.str [],_⟩ :: ts => some (.primitive (.text []),ts)
  | ⟨.number 1,_⟩ :: ts => some (.primitive (.number (.ofNat 1)),ts)
  | ⟨.word "Symbol",_⟩ :: ts => do return (.symbol 1,← take [.lp,.rp] ts)
  | ⟨.word "Function",_⟩ :: ts => do return (.object 5,← take [.dot,.word "prototype"] ts)
  | ⟨.lc,_⟩ :: ⟨.rc,_⟩ :: ts => some (.object 6,ts)
  | _ => none

def callSlice : List Lexeme := [.word "function",.word "callSlice",.lp,.rp,.lc] ++ call ++
  ([.semi,.rc] : List Lexeme)

def failure (key : Place) (ts : Tokens) : Option (Objects.Value × Tokens) := do
  let (v,r) ← atom (← take (lhs key) ts)
  let r ← take [.semi,.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "callSlice"] r
  return (v,← finish r)

/-- A fresh Symbol() and an ordinary literal object each have one identity reserved in
the projected heap. Disallow repeated fresh expressions. -/
def failures (key : Place) : Nat → Tokens → Bool → Bool → Option (List Action)
  | 0, _, _, _ => none
  | fuel+1, ts, sym, obj => do
    let (v,r) ← failure key ts
    let fresh := v == .symbol 1
    let plain := v == .object 6
    guard (!(sym && fresh || obj && plain))
    let rest ← if r.isEmpty then some [] else failures key fuel r (sym || fresh) (obj || plain)
    return .write key v :: .observe .rejected :: rest

def direct (ts : Tokens) : Option Program := do
  let (s,n,r) ← creation ts
  if let some t := take callSlice r then
    return ⟨s,n,.absent,← failures .constructorKey 8 t false false⟩
  let (v,r) ← atom (← take (lhs .constructorKey) r)
  return ⟨s,n,.absent,[.write .constructorKey v,.observe (← check s false (← take [.semi] r))]⟩

def speciesObject := ([.word "var",.word "speciesConstructor",.eq,.lc,.rc,.semi] : List Lexeme)

def repeatSpecies (ts : Tokens) : Option Program := do
  let (s,n,r) ← creation (← take speciesObject ts)
  let t ← take callSlice (← link r)
  return ⟨s,n,.absent,linked :: (← failures .speciesKey 8 t false false)⟩

def returnExpr (save : Bool) (ts : Tokens) : Option (Body × Option Bool × Tokens) := do
  let tok :: _ := ts | none
  guard (!tok.line)
  if let some r := take [.lc,.rc] ts then return (.plain,none,r)
  if let some r := take [.word "arrayBuffer"] ts then return (.source,none,r)
  let r := if save then take [.word "resultBuffer",.eq] ts else some ts
  let ⟨.word c,_⟩ :: r ← take [.word "new"] (← r) | none
  let k ← family c
  let a :: r ← take [.lp] r | none
  let len ← match a.lexeme with
    | .word "length" => some none
    | .number n => if n ≤ 65536 then some (some n) else none
    | _ => none
  return (.buffer len save,some k,← take [.rp] r)

def property (save : Bool) (ts : Tokens) :
    Option (Body × Objects.Value × Option Bool × Tokens) := do
  if let some (v,r) := atom ts then
    guard (!save)
    return (.absent,v,none,← take [.semi] r)
  let r ← take [.word "function",.lp,.word "length",.rp,.lc,.word "return"] ts
  let (body,flavor,r) ← returnExpr save r
  guard (!save || flavor.isSome)
  return (body,.object 4,flavor,← take [.semi,.rc,.semi] r)

def custom (ts : Tokens) : Option Program := do
  let (save,r) := match take [.word "var",.word "resultBuffer",.semi] ts with
    | some t => (true,t)
    | none => (false,ts)
  let (body,v,b,r) ← property save (← take (speciesObject ++ lhs .speciesKey) r)
  let (s,n,r) ← creation r
  guard (b.getD s == s)
  return ⟨s,n,body,[.write .speciesKey v,linked,.observe (← check s save (← link r))]⟩

end Read

def parse (ts : Tokens) : Option Program :=
  Read.direct ts <|> Read.repeatSpecies ts <|> Read.custom ts

end JsProof.Test262.BufferSpecies
