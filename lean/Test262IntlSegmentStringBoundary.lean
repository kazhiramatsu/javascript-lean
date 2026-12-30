import Test262IntlSegmentStringConvert
import Test262IntlSegmentFieldsRun

/-!
The locale condition fixes only the width of the first word segment. The expected text, diagnostic string and converted input are independently computed from each argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentString
open Values Objects


open Intl.SegmentWalk

def Argument.width : Argument → Nat
  | .array | .plain => 1
  | a => a.input.length

def expected (a : Argument) := a.input.take a.width

def Candidate (a : Argument) (ps : List Piece) :=
  a.input = flatten ps ∧ (ps.head?.map fun p => p.text.length) = some a.width

def split : Text → List Piece
  | [] => []
  | c::cs => [⟨c,cs,false⟩]

def witness (a : Argument) :=
  split (expected a) ++ split (a.input.drop a.width)

theorem possible (a : Argument) : Candidate a (witness a) := by
  cases a with
  | flag b => cases b <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

theorem admitted (a : Argument) : IntlSegmentFields.good a.input = true := by
  cases a with
  | flag b => cases b <;> kernel_rfl
  | _ => kernel_rfl

def Collected (a : Argument) (ps : List Piece) (answer : Text) :=
  IntlSegmentFields.Inspected .word a.input ps ∧
  ∃ first tail, run .word a.input 0 ps = first::tail ∧
    first.index = 0 ∧ first.segment = answer ∧ Recorded first

theorem collected {a ps} (ok : Candidate a ps) : Collected a ps (expected a) := by
  obtain ⟨eq,width⟩ := ok
  have ins := IntlSegmentFields.inspected .word (IntlSegmentFields.valid (admitted a)) ps eq
  rcases ps with _|⟨p,ps⟩
  · cases width
  · have w : p.text.length = a.width := Option.some.inj width
    have same : expected a = p.text := by
      rw [expected,← w,eq,flatten,List.take_left]
    exact ⟨ins,_,_,rfl,rfl,same.symm,recorded _⟩

theorem wrong {a other} (bad : other ≠ expected a) :
    ¬ Collected a (witness a) other := by
  rintro ⟨_,e,es,he,_,answer,_⟩
  obtain ⟨_,f,fs,hf,_,value,_⟩ := collected (possible a)
  have h := (List.cons.inj (he.symm.trans hf)).1
  subst e
  exact bad (answer.symm.trans value)

end JsProof.Test262.IntlSegmentString
