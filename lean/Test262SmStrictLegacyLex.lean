import Test262SmStrictSyntaxCompile
import Test262StringLegacyDigits

/-!
Record the origin of a digit escape before checking the strictness of its enclosing code. The digit scanner stops only at a non-decimal position. Keep a lone escaped zero distinct from zero followed by another decimal digit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictLegacy
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)
open SmStrictSyntax (Request Probe)
open StringLegacy (decode digits Digits)

abbrev Input := List Char

def decimal : Input → Digits × Input
  | [] => ([],[])
  | c::cs =>
    if digit c then
      let (ds,tail) := decimal cs
      ((c.toNat-48)::ds,tail)
    else ([],c::cs)

theorem maximal {cs c rest} (run : (decimal cs).2 = c::rest) : digit c = false := by
  induction cs with
  | nil => cases run
  | cons q qs ih =>
    cases d : digit q with
    | true =>
      rw [decimal,d] at run
      exact ih run
    | false =>
      rw [decimal,d] at run
      cases run
      exact d

def forbidden (digits : Digits) : Option Bool := do
  let _ ← decode false digits
  pure (decode true digits).isNone

theorem forbidden_iff {ds} :
    forbidden ds = some true ↔
      (∃ s, StringLegacy.Decoded false ds s) ∧ (∀ v, ¬ StringLegacy.Decoded true ds v) := by
  constructor
  · intro yes
    obtain ⟨s,good,rest⟩ := unpack yes
    refine ⟨⟨s,StringLegacy.decode_iff.mp good⟩,?_⟩
    intro v hit
    change some (decode true ds).isNone = some true at rest
    rw [StringLegacy.decode_iff.mpr hit] at rest
    cases rest
  · rintro ⟨⟨s,good⟩,bad⟩
    exact GeneratorMeta.repack (StringLegacy.decode_iff.mpr good)
      (show some (decode true ds).isNone = some true from by
        cases h : decode true ds with
        | none => rfl
        | some v => exact (bad v (StringLegacy.decode_iff.mp h)).elim)

theorem ordinary_iff {ds} : forbidden ds = some false ↔ ds = [0] := by
  constructor
  · intro yes
    obtain ⟨_,_,rest⟩ := unpack yes
    change some (decode true ds).isNone = some false at rest
    cases h : decode true ds with
    | none => rw [h] at rest;cases rest
    | some v => exact (StringLegacy.strict_iff.mp h).1
  · rintro rfl; rfl

-- Consume all escaped runs up to the matching delimiter. The one raw
-- suffix admitted after a run is x, a non-decimal code unit.
def escapes (q : Char) : Nat → Input → Option (Bool × Input)
  | 0,_ => none
  | n+1,'\\'::cs => do
    let (ns,t) := decimal cs
    let bad ← forbidden ns
    match t with
    | '\\'::rest =>
      let (more,tail) ← escapes q n ('\\'::rest)
      pure (bad || more,tail)
    | 'x'::r::tail => if q == r then some (bad,tail) else none
    | r::tail => if q == r then some (bad,tail) else none
    | _ => none
  | _,_ => none

def octal (cs : Input) : Option Input := do
  let (ns,t) := decimal cs
  guard (!ns.isEmpty && ns.all (fun n => n < 8))
  if let c::_ := t then
    guard (!idPart c && c != '\\' && c != '.')
  pure t

def piece (line : Bool) (c : Char) (cs : Input) :
    Option (JsProof.Test262.Runtime.Lex.Part × Input) := do
  if c == '0' && cs.head?.any digit then
    return (.symbol (.word "#octal"),← octal cs)
  if c == '"' || c == '\'' then
    if let '\\'::d::_ := cs then
      if digit d then
        let (bad,t) ← escapes c (cs.length+1) cs
        return (.symbol (.word (if bad then "#legacy" else "#nul")),t)
  SmGeneratorSyntax.piece line c cs

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩

def tokens (s : Text) : Option Tokens := do
  guard (s.all (fun u => u < 128))
  let cs := SmGeneratorSyntax.code s
  guard (cs.map Char.toNat = s)
  Numeral.Scanner.Stream.scan piece (s.length+1) false cs

def Spelled (s : Text) (ts : Tokens) :=
  s.all (fun u => u < 128) = true ∧ (SmGeneratorSyntax.code s).map Char.toNat = s ∧
    Numeral.Scanner.Stream.Scanned piece false (SmGeneratorSyntax.code s) ts

theorem spelled {s ts} (ok : tokens s = some ts) : Spelled s ts := by
  obtain ⟨_,a,b⟩ := unpack ok
  obtain ⟨_,eq,tail⟩ := unpack b
  refine ⟨guarded a,?_,Numeral.Scanner.Stream.sound tail⟩
  by_cases h : (SmGeneratorSyntax.code s).map Char.toNat = s
  · exact h
  · rw [guard,ite_eq_right h] at eq; cases eq

end JsProof.Test262.SmStrictLegacy
