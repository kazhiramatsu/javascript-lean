import Test262RegExpNestTerms

/-! Reuse the array observation reader for named properties and
the loop body. The final index binding must be distinct from all
other variables. Check the entire Script through the closing brace. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpNest
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens)
open RegExpArray.Parser (property body)

def fields (h : Header) (expected : String) : Tokens → Option Tokens
  | .word left :: .dot :: .word "index" :: .gt :: .decimal 0 :: .semi ::
      .word right :: .dot :: .word "input" :: .gt :: .word input :: .semi :: ts => do
    guard (left = expected ∧ right = expected ∧ input = h.s)
    return ts
  | _ => none

def observations (out expected : String) (ts : Tokens) : Option String := do
  let view : RegExpArray.Parser.Names := ⟨none,out,expected,none⟩
  let ts ← property view "length" ts
  let ts ← property view "index" ts
  let .word "for" :: .lp :: .word "var" :: .word i :: .gt :: .decimal 0 :: .semi ::
      .word test :: .logical .coalesce :: .word source :: .dot :: .word "length" ::
      .semi :: .word update :: .question :: .rp :: .lc :: rest ← property view "input" ts | none
  guard (i = test ∧ i = update ∧ source = expected)
  let [] ← body view i rest | none
  return i

def read (ts : Tokens) : Option Program := do
  let (h,ts) ← header ts
  let (cursor,ts) ← pattern h ts
  let ((rx,out,expected),ts) ← invocation h ts
  let (pushes,ts) ← expectation h cursor expected ts
  let atIndex ← observations out expected (← fields h expected ts)
  let x := Names.mk h.s h.op h.close h.pattern h.depth cursor rx out expected atIndex
  return ⟨x,h.input,h.n,h.capture,pushes⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let p ← Parser.read (ts.map (·.kind))
  guard (supported p)
  return p

theorem violated (ok : parse ts = some p) (bad : check p = false) : Counterexample p := by
  unfold parse at ok
  obtain ⟨_,_,done⟩ := Objects.Assign.bind_some_iff.mp ok
  dsimp only [guard] at done
  split at done
  next yes => cases done;exact mismatch yes bad
  next => cases done

end JsProof.Test262.RegExpNest
