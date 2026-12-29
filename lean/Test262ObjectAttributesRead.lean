import Test262ObjectAttributesOutcome
import Test262ForInGuardLex
import Test262NumeralLex

/-!
Read all numeric and Boolean inputs, every expected count, the deletion result and the excluded type. Increment and throw retain their line restrictions, including comments. Only the first loop in the three-trial program declares the iteration variable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ObjectAttributes
open Values (Text Number)
open GeneratorMeta (V key ascii str num flag fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor Key)
open ReferenceDelete (context start put read own ordinary constant)
open ReferenceFields (World get write hooks CheckedGet CheckedSet)
open AnnexProperty (allowed permit)
open AccessorCatalogue (Family realm numeric)

open AsyncFromSync (take numberToken textToken)

abbrev Tokens := Runtime.Tokens

def readPart (line : Bool) (c : Char) (cs : Runtime.Input) :
    Option (Runtime.Lex.Part × Runtime.Input) :=
  if c = '>' then some (.symbol (.word ">"),cs)
  else ForInGuard.piece line c cs

def lex (s : String) : Result Tokens :=
  match Numeral.Scanner.Stream.scan readPart (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported property attribute token"

namespace Read

def integer (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,t) ← numberToken ts
  guard (n ≤ 1000)
  pure (n,t)

def boolean : Tokens → Option (Bool × Tokens)
  | ⟨.word "true",_⟩::t => some (true,t)
  | ⟨.word "false",_⟩::t => some (false,t)
  | _ => none

def diagnostic (rest : List Runtime.Lexeme) (ts : Tokens) : Option Tokens := do
  let t ← take [.rp,.lc] ts
  take [.rc] (← ForInGuard.testError rest t)

def fixed (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "var",.word "__e",.eq,.word "Math",.dot,.word "E",.semi] ts
  let (rhs,t) ← integer (← take [.word "Math",.dot,.word "E",.eq] t)
  let t ← take [.semi,.word "if",.lp,.word "Math",.dot,.word "E",ForInGuard.ne,.word "__e"] t
  pure (.fixed rhs,← diagnostic [] t)

def deleted (ts : Tokens) : Option (Program × Tokens) := do
  let t ← take [.word "if",.lp,.word "delete",.word "Number",.dot,.word "NaN",ForInGuard.ne] ts
  let (v,t) ← boolean t
  let t ← diagnostic [.plus,.lp,.word "delete",.word "Number",.dot,.word "NaN",.rp] t
  let t ← take [.semi,.word "if",.lp,.word "typeof",.lp,.word "Number",.dot,.word "NaN",.rp,.same] t
  let (s,t) ← textToken t
  pure (.permanent v s,← take [.semi] (← diagnostic [] t))

def count (fresh declared : Bool) (variableName source : String) (comparison : Runtime.Lexeme)
    (ts : Tokens) : Option (Nat × Tokens) := do
  let t ← if fresh then take [.word "var"] ts else pure ts
  let t ← take [.word "count",.eq,.number 0,.semi,.word "for",.lp] t
  let t ← if declared then take [.word "var"] t else pure t
  let t ← take [.word variableName,.word "in",.word source,.rp,.word "count"] t
  let ⟨.increment,false⟩::t := t | none
  let (n,t) ← integer (← take [.semi,.word "if",.lp,.word "count",comparison] t)
  pure (n,← diagnostic [.plus,.lp,.word "count",.rp] t)

def fromNumber (ts : Tokens) : Option (Program × Tokens) := do
  let (n,t) ← count true false "p" "Number" (.word ">") ts
  pure (.hidden n,t)

def trial (first : Bool) (name : String) (d : Data) (ts : Tokens) : Option (Trial × Tokens) := do
  let (n,t) ← count first first "property" name ForInGuard.ne ts
  pure (⟨d,n⟩,t)

def literal (ts : Tokens) : Option (Trial × Tokens) := do
  let t ← take [.word "var",.word "obj",.eq,.lc,.word "bar",.colon] ts
  let (bar,t) ← boolean t
  let (n,t) ← integer (← take [.comma,.word "some",.colon] t)
  let (s,t) ← textToken (← take [.comma,.word "foo",.colon] t)
  trial true "obj" ⟨bar,n,s⟩ (← take [.rc,.semi] t)

def finish (name : String) (bar : Bool) (ts : Tokens) : Option (Trial × Tokens) := do
  let (n,t) ← integer (← take [.word name,.dot,.word "some",.eq] ts)
  let (s,t) ← textToken (← take [.semi,.word name,.dot,.word "foo",.eq] t)
  trial false name ⟨bar,n,s⟩ (← take [.semi] t)

def extend (ts : Tokens) : Option (Trial × Tokens) := do
  let t ← take [.word "var",.word "obj_",.eq,.lc,.word "bar",.colon] ts
  let (bar,t) ← boolean t
  finish "obj_" bar (← take [.rc,.semi] t)

def construct (ts : Tokens) : Option (Trial × Tokens) := do
  let t ← take [.word "var",.word "obj__",.eq,.word "new",.word "Object",.lp,.rp,.semi] ts
  let (bar,t) ← boolean (← take [.word "obj__",.dot,.word "bar",.eq] t)
  finish "obj__" bar (← take [.semi] t)

def objects (ts : Tokens) : Option (Program × Tokens) := do
  let (a,t) ← literal ts
  let (b,t) ← extend t
  let (c,t) ← construct t
  pure (.objects a b c,t)

def script (ts : Tokens) : Option (Program × Tokens) :=
  match ts with
  | ⟨.word "var",_⟩::⟨.word "__e",_⟩::_ => fixed ts
  | ⟨.word "if",_⟩::_ => deleted ts
  | ⟨.word "var",_⟩::⟨.word "count",_⟩::_ => fromNumber ts
  | _ => objects ts

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,parsed,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact parsed
    | cons => cases ok
  · exact fun ok => repack ok rfl

end JsProof.Test262.ObjectAttributes
