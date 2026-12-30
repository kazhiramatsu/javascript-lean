import Test262SmStrictWritesOperation
import ObjectRegExpAllocation
import Test262RegExpParse

/-!
Lex a literal only at the initializer in an eval expression. Reuse the grammar checker after preserving both delimiters. String initializers, unknown flags and unsupported patterns cannot stand in for a RegExp.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictLast
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open Objects.Update (Operation)

open RegExpConstructor (raw complete)
open RegExpExec (lastKey)
open SmStrictWrites (Store calls props pureExpr deletion)

abbrev Program := List Row
abbrev lex := SmGeneratorSyntax.lex

def rows : Nat → Tokens → Option Program
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (r,t) ← SmStrictBehavior.row t
    pure (r::(← rows n t))

def parse (ts : Tokens) := rows (ts.length+1) ts

-- In the accepted grammar a slash is only permitted at the beginning
-- of a complete no-flags literal in the variable initializer. The marker
-- contains both delimiters and cannot be a source identifier or string.
def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (JsProof.Test262.Runtime.Lex.Part × List Char) := do
  if c == '/' then
    let body := cs.takeWhile Char.isAlpha
    let '/'::tail := cs.dropWhile Char.isAlpha | none
    guard (!body.isEmpty)
    return (.symbol (.word (String.ofList ('/'::(body++['/'])))),tail)
  SmStrictSyntax.read line c cs

def tokens (s : Text) : Option Tokens := do
  guard (s.all (fun u => u < 128))
  let cs := SmGeneratorSyntax.code s
  guard (cs.map Char.toNat = s)
  Numeral.Scanner.Stream.scan piece (s.length+1) false cs

inductive Action where
  | write (n : Nat)
  | remove

structure Query where
  strict : Bool
  literal : String
  pattern : RegExpSyntax.Literal
  action : Action

def access := [Lexeme.word "r",.dot,.word "lastIndex"]

def operation (t : Tokens) : Option Action := do
  if let some rest := take ([.word "delete"] ++ access) t then
    let [] ← finish rest | none
    return .remove
  let (n,t) ← numberToken (← take (access ++ [.eq]) t)
  let [] ← finish (← take ([.semi] ++ access) t) | none
  pure (.write n)

def read (s : Text) : Option Query := do
  let (d,ts) := SmStrictSyntax.prologue (← tokens s)
  let ⟨.word name,_⟩::⟨.semi,_⟩::tail ← take [.word "var",.word "r",.eq] ts | none
  let r ← RegExpSyntax.literal name
  pure ⟨SmStrictSyntax.mode false d,name,r,← operation tail⟩

theorem parsed {s q} (hit : read s = some q) :
    ∃ ts first semi t, Numeral.Scanner.Stream.Scanned piece false (SmGeneratorSyntax.code s) ts ∧
      q.strict = SmStrictSyntax.mode false (SmStrictSyntax.prologue ts).1 ∧
      take [.word "var",.word "r",.eq] (SmStrictSyntax.prologue ts).2 =
        some (⟨.word q.literal,first⟩::⟨.semi,semi⟩::t) ∧
      RegExpSyntax.literal q.literal = some q.pattern ∧ operation t = some q.action := by
  obtain ⟨ts,lex,ok⟩ := unpack hit
  obtain ⟨_,_,lex⟩ := unpack lex
  obtain ⟨_,_,lex⟩ := unpack lex
  obtain ⟨rest,decl,ok⟩ := unpack ok
  cases rest with
  | nil => cases ok
  | cons a rest =>
    obtain ⟨a,first⟩ := a
    cases a <;> try cases ok
    cases rest with
    | nil => cases ok
    | cons b t =>
      obtain ⟨b,last⟩ := b
      cases b <;> try cases ok
      obtain ⟨r,compiled,ok⟩ := unpack ok
      obtain ⟨op,seen,ok⟩ := unpack ok
      cases ok
      exact ⟨ts,first,last,t,Numeral.Scanner.Stream.sound lex,rfl,decl,compiled,seen⟩

end JsProof.Test262.SmStrictLast
