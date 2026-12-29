import Test262GradualUnderflowLoops
import Test262NumeralLex
import Test262RoundMV
import Test262AsyncFromSyncSyntax

/-!
Every decimal token is scanned as one uninterrupted spelling. Retain the original coefficient and exponent for the 20-significant-digit latitude in RoundMVResult. Equal demands agreement of every allowed decimal reading, including the exact coefficient.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GradualUnderflow
open Values (Text Number)
open Values.Binary64 (infinity unit units)
open Decimal (scale scale_pos)
open GeneratorMeta (V key num unpack repack)
open AnnexProperty (allowed permit)

abbrev Tokens := Runtime.Tokens
abbrev Literal := RoundMV.Literal

def part (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  match c,cs with
  | '<','='::tail => some (.symbol (.word "<="),tail)
  | '<','!'::_ | '<','<'::_ | '>','>'::_ | '>','='::_ | '-','-'::'>'::_ => none
  | '<',_ => some (.symbol (.word "<"),cs)
  | '>',_ => some (.symbol (.word ">"),cs)
  | '-','-'::tail => some (.symbol (.word "--"),tail)
  | _,_ => Numeral.Scanner.read line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported multiplication test token"

theorem scanned (tokens : lex s = .ok ts) :
    Numeral.Scanner.Stream.Scanned part false (bytes s) ts := by
  rw [lex] at tokens
  split at tokens
  next ok => cases tokens; exact Numeral.Scanner.Stream.sound ok
  next => cases tokens

def numeral (s : Text) : Option Literal := do
  let a ← Numeral.shape s
  guard (a.base = 10 ∧ a.legacy = false)
  let ds ← Numeral.strip 10 false a.digits
  let .decimal false c e ← NumericText.decimal ds | none
  pure ⟨false,c,e⟩

def DecimalLiteral (s : Text) (l : Literal) :=
  ∃ a ds, Numeral.shape s = some a ∧ a.base = 10 ∧ a.legacy = false ∧
    Numeral.Spelling 10 false a.digits ds ∧
    NumericText.decimal ds = some (.decimal false l.coefficient l.exponent) ∧
    l.negative = false

theorem numeral_iff : numeral s = some l ↔ DecimalLiteral s l := by
  constructor
  · intro ok
    obtain ⟨a,shape,ok⟩ := unpack ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    obtain ⟨ds,spelling,ok⟩ := unpack ok
    obtain ⟨lit,hit,ok⟩ := unpack ok
    cases lit with
    | decimal b c e =>
      cases b <;> cases ok
      exact ⟨a,ds,shape,(allowed valid).1,(allowed valid).2,Numeral.spelling spelling,hit,rfl⟩
    | _ => cases ok
  · rintro ⟨a,ds,shape,base,old,spelling,dec,sign⟩
    obtain ⟨neg,c,e⟩ := l
    cases sign
    exact repack shape (repack (permit ⟨base,old⟩) (repack spelling.result (repack dec rfl)))

def constant : Tokens → Option (Literal × Tokens)
  | ⟨.word x,_⟩::ts => do pure (← numeral ((bytes x).map Char.toNat),ts)
  | _ => none

def Equal (l : Literal) (x : Number) := decide (RoundMV.evaluate l = some x)

theorem equal_iff : Equal l x = true ↔ RoundMV.Stable l x := by
  rw [Equal,decide_eq_true_eq,RoundMV.evaluate_iff]

theorem robust (ok : Equal l x = true) (chosen : RoundMV.Choice l.coefficient c)
    (actual : RoundMV.rounded l c y) : y = x :=
  RoundMV.choice_unique (equal_iff.mp ok) chosen actual

end JsProof.Test262.GradualUnderflow
