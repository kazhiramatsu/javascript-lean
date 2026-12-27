import Test262TypedArrayDetachSyntax

/-! Read argument identities, independent assertions, expected exception
class and the whole helper selection. No script prefix is sufficient. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.TypedArrayDetach
open TypedArrayBrands TypedArrayFamily TypedArrayStates TypedArraySetup TypedArrayInstances

namespace Parser

def expected (l : Locals) : Reader Expected
  | .decimal n :: xs => if n ≤ 4096 then some (.numeric n,xs) else none
  | .sign true :: .decimal 0 :: xs => some (.negativeZero,xs)
  | .word ctor :: .dot :: .word "name" :: xs =>
    if l.ctor = ctor then some (.name,xs) else none
  | .word name :: xs => do
    if l.buffer = some name then return (.buffer,xs)
    guard (l.sample = name)
    return (.sample,xs)
  | _ => none

def args (g : Globals) (ts : Tokens) : Option (Arguments × Tokens) :=
  match g,ts with
  | .empty,.rp :: xs => some (.empty,xs)
  | .empty,.decimal 0 :: .rp :: xs => some (.zero,xs)
  | .empty,.bigint 0 :: .rp :: xs => some (.bigZero,xs)
  | .poison name t,.word x :: .rp :: xs =>
    if x = name then some (.poison t,xs) else none
  | .poison name .valueOf,.word x :: .comma :: .word y :: .rp :: xs =>
    if x = name ∧ y = name then some (.twice,xs) else none
  | .effects a b,.word x :: .comma :: .word y :: .rp :: xs =>
    if x = a.object ∧ y = b.object then some (.flagged a.value b.value,xs) else none
  | _,_ => none

def observe (name : String) : Tokens → Option Tokens
  | .word "assert" :: .lp :: .word x :: rest => do
    guard (name = x)
    AccessorScripts.Parser.endAssertion rest
  | _ => none

def effectChecks (g : Globals) (ts : Tokens) : Option Tokens := do
  let .effects a b := g | return ts
  observe b.flag (← observe a.flag ts)

def errorName : String → Option ErrorName
  | "TypeError" => some .typeError
  | "RangeError" => some .rangeError
  | "Test262Error" => some .testError
  | _ => none

def closure : Tokens → Option Tokens
  | .word "function" :: .lp :: .rp :: .lc :: xs
  | .lp :: .rp :: .word "=>" :: .lc :: xs => some xs
  | _ => none

def probe (g : Globals) (l : Locals) : Reader Probe
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let .empty := g | none
    let (r,.comma :: xs) ← TypedArrayBrands.Parser.reference xs | none
    guard (r.base.name == l.sample && !r.base.prototype)
    let getter ← TypedArrayConcrete.Parser.readGetter (← r.member)
    let (rhs,xs) ← expected l xs
    return (.same getter rhs,← AccessorScripts.Parser.endAssertion xs)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word exc :: .comma :: xs => do
    let .word sample :: .dot :: .word name :: .lp :: xs ← closure xs | none
    guard (sample = l.sample ∧ (identifier name ∨ name = "with"))
    let (args,.semi :: .rc :: xs) ← args g xs | none
    return (.raises name args (← errorName exc),
      ← effectChecks g (← AccessorScripts.Parser.endAssertion xs))
  | _ => none

def finish (selection : Selection) (ts : Tokens) : Option Unit := do
  let .rc :: .comma :: .word "null" :: .comma :: xs := ts | none
  let tail ← match selection,xs with
    | .mutable,.word "null" :: rest => some rest
    | .buffers,.lb :: .text name :: .rb :: rest =>
      if name = Assignments.ascii "arraybuffer" then some rest else none
    | _,_ => none
  let [.comma,.lb,.text name,.rb,.rp,.semi] := tail | none
  guard (name = Assignments.ascii "immutable")

def program (ts : Tokens) : Option Program := do
  let (g,xs) ← globals ts
  let ((family,ctor,maker),xs) ← start xs
  let ((l,q),xs) ← allocation ctor maker xs
  guard (fresh g l && decide (q.count ≤ 4096))
  let .word "$DETACHBUFFER" :: .lp :: .word sample :: .dot :: .word "buffer" ::
    .rp :: .semi :: xs ← reset g xs | none
  guard (sample = l.sample)
  let (action,xs) ← probe g l xs
  finish q.selection xs
  return ⟨family,q,action⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)

end JsProof.Test262.TypedArrayDetach
