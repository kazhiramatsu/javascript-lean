import FlowClassCollectorBounds

/-! Extract the numeric guard from the complete source parser, after declaration, method call and name validation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCollect.CollectionFlow
open Objects
open Objects.Assign (indexKey lengthKey)
open Objects.RegExpExec (lastKey)
open Objects.PostTest (Action)
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence)
open RegExpMatchOrder (Log cursor advance Recorded)
open RegExpCursor (Invoked argument)
open RegExpSteps (ops)
open StringScripts (World)
variable {h t u : World} {p : Program} {q : Loop} {l : Log} {i n j atPos : Nat}
  {a : Action Exit} {why : Exit} {b : Option Nat} {s : Text}

open TypedArrayBrands (Tokens)
open RegExpArray.Parser (Names items property)
open RegExpWord.Parser (fresh)

/- Name the three continuations so the equations for failed patterns
   can be inverted constructively, without choosing a token list. -/
private def called (r matched expected out : String) (src : RegExpSyntax.Literal)
    (want : List Datum) : ((RegExpCursor.Method × Text) × Tokens) → Option Program
  | ((.exec,s),.semi :: xs) => do
    let (bound,xs) ← Parser.push matched out xs
    let names := Names.mk (some r) expected matched (some out)
    Parser.checks names (← property names "length" xs)
    return ⟨src,want,s,bound⟩
  | _ => none

private def listed (r matched expected : String) (src : RegExpSyntax.Literal) :
    (List Datum × Tokens) → Option Program
  | (want,.semi :: .word "do" :: .lc :: .word "var" :: .word out :: .gt :: xs) => do
    guard (fresh [r,matched,expected] out)
    called r matched expected out src want (← RegExpCursor.Parser.invoke r xs)
  | _ => none

private def declared : ((String × RegExpSyntax.Literal) × Tokens) → Option Program
  | ((r,src),.word "var" :: .word matched :: .gt :: .lb :: .rb :: .semi ::
      .word "var" :: .word expected :: .gt :: .lb :: tail) => do
    guard (fresh [r] matched ∧ fresh [r,matched] expected)
    listed r matched expected src (← items tail.length tail)
  | _ => none

theorem read_bound {ts} (ok : Parser.read ts = some p) (bound : p.bound = some n) :
    n ≤ 128 := by
  apply Decidable.byContradiction
  intro bad
  change Option.bind (RegExpCursor.Parser.declaration [] ts) declared = some p at ok
  obtain ⟨input,_,rest⟩ := Assign.bind_some_iff.mp ok
  suffices declared input = none by rw [this] at rest; cases rest
  apply declared.eq_2
  intro r src matched expected tail shape
  cases shape
  rw [declared.eq_1] at rest
  obtain ⟨_,_,more⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨cols,_,last⟩ := Assign.bind_some_iff.mp more
  suffices listed r matched expected src cols = none by rw [this] at last; cases last
  apply listed.eq_2
  intro want out xs shape
  cases shape
  rw [listed.eq_1] at last
  obtain ⟨_,_,after⟩ := Assign.bind_some_iff.mp last
  obtain ⟨row,_,invoked⟩ := Assign.bind_some_iff.mp after
  suffices called r matched expected out src want row = none by rw [this] at invoked;cases invoked
  apply called.eq_2
  intro s more shape
  cases shape
  rw [called.eq_1] at invoked
  obtain ⟨⟨b,rest⟩,push,after⟩ := Assign.bind_some_iff.mp invoked
  obtain ⟨_,_,next⟩ := Assign.bind_some_iff.mp after
  obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp next
  cases done
  change b = some n at bound
  cases bound
  exact bad (push_bound push)

theorem read_safe {ts} (ok : Parser.read ts = some p) : Safe p.bound := by
  cases eq : p.bound with
  | none => trivial
  | some n => exact Nat.le_trans (read_bound ok eq) (by decide)

theorem parsed_safe {ts} (ok : parse ts = some p) : Safe p.bound := by
  rw [parse] at ok
  obtain ⟨_,_,read⟩ := Assign.bind_some_iff.mp ok
  exact read_safe read

end JsProof.Test262.RegExpCollect.CollectionFlow
