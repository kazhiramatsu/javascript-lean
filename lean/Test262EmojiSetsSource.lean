import RegExpEmojiInput
import Test262ClassSets

/-! An exact printable grammar for the generated Script calls to
testPropertyOfStrings. Each argument to the assertion helper uses
the same property name as the regular expression. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.EmojiSets
open RegExp.Emoji
open RegExp.Property.Spelling (part hex)

def spelling (n : Nat) : List Char :=
  if 128 ≤ n ∧ n < 256 then ['\\','x',hex (n/16),hex n] else ClassSets.escape n

def literal (xs : List Nat) := '"' :: xs.flatMap spelling ++ ['"']

def printable (s : Strings) := s.all fun xs => xs.all ClassSets.printable

def start (p : Category) :=
  "\n\ntestPropertyOfStrings({\n  regExp: /^\\p{" ++ p.label ++
    "}+$/v,\n  expression: \"\\\\p{" ++ p.label ++ "}\",\n  matchStrings: ["

def ending : Option Strings → String
  | none => "\n  ],\n});\n"
  | some no => "\n  ],\n  nonMatchStrings: [" ++ part literal true no ++
      RegExp.Property.Spelling.close no.isEmpty ++ ",\n});\n"

def body (p : Category) (yes : String) (no : Option Strings) :=
  start p ++ yes ++ ending no

structure Program where
  category : Category
  positive : Strings
  negative : Option Strings
  deriving Lean.ToExpr

def Program.source (s : Program) : String :=
  body s.category (part literal true s.positive) s.negative

def negatives (e : Edition) (p : Category) : Option Strings → Bool
  | none => true
  | some ss => printable ss && denied e p ss

def positives (e : Edition) (p : Category) (ss : Strings) :=
  !ss.isEmpty && printable ss && words e p ss

def Program.check (s : Program) (e : Edition) :=
  positives e s.category s.positive && decide (s.positive.length ≤ 4096) &&
    negatives e s.category s.negative

end JsProof.Test262.EmojiSets
