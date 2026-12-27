import Test262SpeciesPropertySyntax

/-! Full token consumption. The shared descriptor parser reads both the
Object.defineProperty arguments and the final verifyProperty statement.
Each descriptor has four distinct literal fields in arbitrary order. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.SpeciesProperties
open Objects

namespace Parser

private def definition (target : String) : Reader Property
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word x :: .comma :: xs => do
    guard (x == target)
    let (key,.comma :: rest) ← DescriptorScripts.Parser.expr xs | none
    let (desc,.rp :: .semi :: tail) ← DescriptorScripts.Parser.expr rest | none
    return (⟨key,desc⟩,tail)
  | _ => none

private def ctor : Reader Constructor
  | .word "function" :: .lp :: .word arg :: .rp :: .lc :: xs => do
    if let .word "var" :: .word localId :: .gt :: .word "new" :: .word "Array" :: .lp ::
        .decimal 0 :: .rp :: .semi :: rest := xs then
      let (desc,.word "return" :: .word ret :: .semi :: .rc :: .semi :: tail) ←
        definition localId rest | none
      guard (ret == localId)
      return (⟨arg,some localId,desc⟩,tail)
    let (desc,.rc :: .semi :: tail) ← definition "this" xs | none
    return (⟨arg,none,desc⟩,tail)
  | _ => none

def early : Reader (Option (String × Constructor))
  | .word "var" :: .word id :: .gt :: .word "function" :: xs => do
    let (c,tail) ← ctor (.word "function" :: xs)
    return (some (id,c),tail)
  | xs => some (none,xs)

def assignment (prior : Option (String × Constructor)) (id : String) :
    Reader (Option String × Constructor)
  | .word owner :: .dot :: .word "constructor" :: .lb :: .word "Symbol" :: .dot ::
      .word "species" :: .rb :: .gt :: xs => do
    guard (owner == id)
    match prior with
    | some (bound,c) =>
      let .word ref :: .semi :: tail := xs | none
      guard (bound == ref)
      return ((some bound,c),tail)
    | none =>
      let (c,tail) ← ctor xs
      return ((none,c),tail)
  | _ => none

private def operation : Reader Operation
  | .word "map" :: .lp :: .word "function" :: .lp :: .rp :: .lc :: .word "return" ::
      .decimal n :: .semi :: .rc :: .rp :: .semi :: tail => do
    guard (n ≤ ArraySearch.limit)
    return (.map n,tail)
  | .word "filter" :: .lp :: .word "function" :: .lp :: .rp :: .lc :: .word "return" ::
      .word "true" :: .semi :: .rc :: .rp :: .semi :: tail => some (.filter,tail)
  | .word "flat" :: .lp :: .decimal 1 :: .rp :: .semi :: tail => some (.flat,tail)
  | .word "flatMap" :: .lp :: .word "function" :: .lp :: .word formal :: .rp :: .lc ::
      .word "return" :: .word result :: .semi :: .rc :: .rp :: .semi :: tail => do
    guard (SpeciesScripts.Parser.name formal && formal == result)
    return (.flatMap,tail)
  | _ => none

def all (xs : Tokens) : Option Program := do
  let (prior,xs) ← early xs
  let (.assign true id (.array items nested),xs) ← SpeciesScripts.Parser.statement xs | none
  let (.write (.name ref) k (.record none),xs) ← SpeciesScripts.Parser.statement xs | none
  guard (ref == id && k == ArraySpecies.ctorKey)
  let ((globalName,c),.word "var" :: .word result :: .gt :: .word source :: .dot :: rest) ←
    assignment prior id xs | none
  guard (source == id)
  let (op,last) ← operation rest
  let (.verify (.name obj) key expected false,[]) ← DescriptorScripts.Parser.statement last | none
  guard (obj == result)
  return ⟨globalName,c,id,items,nested,op,result,⟨key,expected⟩⟩

end Parser

private def direct (tok : Lex.Token) : Bool :=
  match tok.kind with
  | .word "Math" | .word "Number" | .sign _ => false
  | _ => true

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all direct)
  let p ← Parser.all (ts.map Lex.Token.kind)
  guard (valid p)
  return p

theorem parsed {ts : Lex.Tokens} {p : Program} (ok : parse ts = some p) : valid p = true := by
  obtain ⟨_,_,body⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨q,_,rest⟩ := Assign.bind_some_iff.mp body
  cases closed : valid q with
  | false => rw [closed] at rest;cases rest
  | true => rw [closed] at rest;cases rest;exact closed

end JsProof.Test262.SpeciesProperties
