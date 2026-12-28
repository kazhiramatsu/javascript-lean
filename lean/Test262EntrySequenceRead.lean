import Test262EntrySequenceLoop

set_option backward.match.sparseCases false
namespace JsProof.Test262.EntrySequence
open DescriptorScripts.Parser (Reader Tokens)

def compareTrace : Option Hooks → Reader (Option (List Values.Text))
  | none,ts => some (none,ts)
  | some info,.word "assert" :: .dot :: .word "compareArray" :: .lp ::
    .word e :: .comma :: .lb :: ts => do
    guard (info.effects == e)
    let (expected,rest) ← EntryArray.strings ts
    return (some expected,← EntryArray.finish rest)
  | _,_ => none

def observations (result : String) :
    Nat → Tokens → Option (List (Values.Text × Values.Text))
  | _,[] => some []
  | fuel+1,.word "assert" :: .dot :: .word "sameValue" :: .lp :: .word x ::
    .lb :: .text key :: .rb :: .comma :: .text value :: more => do
    guard (result == x && DescriptorScripts.ordinaryName key)
    return (key,value) :: (← observations result fuel (← EntryArray.finish more))
  | _,_ => none

def reader (ts : Tokens) : Option Code := do
  let (hooks,.word "var" :: .word source :: .gt :: .lc :: .lb :: .word "Symbol" ::
    .dot :: .word "iterator" :: .rb :: .colon :: .word "function" ::
    .lp :: .rp :: .lc :: opening) ← setup ts | none
  let (counter,style,choices,.word "var" :: .word result :: .gt :: .word "Object" ::
    .dot :: .word "fromEntries" :: .lp :: .word receiver :: .rp ::
    .semi :: body) ← factoryBody hooks opening | none
  let locals := match hooks with
    | none => []
    | some info => [info.builder,info.effects]
  guard (receiver == source && EntryArray.fresh (source :: result :: counter :: locals))
  let (expected,tail) ← compareTrace hooks body
  let checks ← observations result (tail.length+1) tail
  guard (!checks.isEmpty)
  return ⟨style,choices,expected,checks⟩

def restricted (ts : Lex.Tokens) :=
  EntryArray.restricted ts && DescriptorScripts.contiguous ts

def parse (ts : Lex.Tokens) : Option (List Code) := do
  guard (restricted ts)
  return [← reader (ts.map Lex.Token.kind)]

theorem parsed (ok : parse ts = some p) :
    restricted ts = true ∧ ∃ c, reader (ts.map Lex.Token.kind) = some c ∧ p = [c] := by
  obtain ⟨boundary,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨c,read,done⟩ := Objects.Assign.bind_some_iff.mp more
  cases done
  exact ⟨boundary,c,read,rfl⟩

end JsProof.Test262.EntrySequence
