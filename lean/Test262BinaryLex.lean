import Test262BinarySource
import Test262GlobalNames

/-!
A Script scanner for operator expressions. Preserve adjacent tokens
such as >>>, ** and == as single units. A member of an unsupported
compound assignment must not be reinterpreted as a shorter operator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BinaryScript
open Values

open JsProof.Test262.Runtime (Lexeme Input)
abbrev Tokens := Runtime.Tokens

namespace Lex
open JsProof.Test262.Runtime.Lex (Part)

def punct (s : String) (rest : Input) : Option (Part × Input) :=
  some (.symbol (.word s),rest)

def read (line : Bool) (c : Char) (cs : Input) : Option (Part × Input) :=
  match c,cs with
  | 'f', 'u'::'n'::'c'::'t'::'i'::'o'::'n'::tail =>
    -- Annotate the keyword only. Parsing still receives all the
    -- original tokens that follow it, with their line terminators.
    match Numeral.Scanner.read line c cs with
    | some (.symbol (.word "function"),rest) => punct (FunctionText.token tail) rest
    | other => other
  | '/', '/' :: _ | '/', '*' :: _ => Runtime.Lex.read false line c cs
  | '<', '!' :: '-' :: '-' :: _ => none
  | '>', '>' :: '=' :: _ | '<', '<' :: '=' :: _ => none
  | '*', '*' :: '=' :: _ | '/', '=' :: _ | '%', '=' :: _ | '^', '=' :: _
  | '|', '=' :: _ | '&', '=' :: _ | '|', '|' :: '=' :: _ => none
  | '>', '>' :: '>' :: rest =>
    if rest.head?.any (· == '=') then none else punct ">>>" rest
  | '>', '>' :: rest => punct ">>" rest
  | '<', '<' :: rest => punct "<<" rest
  | '*', '*' :: rest => punct "**" rest
  | '<', '=' :: rest => punct "<=" rest
  | '>', '=' :: rest => punct ">=" rest
  | '=', '=' :: '=' :: _ | '!', '=' :: '=' :: _ => Numeral.Scanner.read line c cs
  | '=', '=' :: rest => punct "==" rest
  | '!', '=' :: rest => punct "!=" rest
  | '&', '&' :: _ => Runtime.Lex.read false line c cs
  | '|', '|' :: rest => punct "||" rest
  | '<', _ => punct "<" cs
  | '>', _ => punct ">" cs
  | '/', _ => punct "/" cs
  | '%', _ => punct "%" cs
  | '^', _ => punct "^" cs
  | '&', _ => punct "&" cs
  | '|', _ => punct "|" cs
  | '~', _ => punct "~" cs
  | _,_ =>
    if c.toNat = 194 && cs.head?.any (·.toNat == 160) then some (.space line,cs.drop 1)
    else Numeral.Scanner.read line c cs

abbrev scan := Numeral.Scanner.Stream.scan read
abbrev Scanned := Numeral.Scanner.Stream.Scanned read

theorem sound {fuel line cs ts} (h : scan fuel line cs = some ts) :
    Scanned line cs ts := Numeral.Scanner.Stream.sound h

theorem unique {line cs ts us} (a : Scanned line cs ts) (b : Scanned line cs us) :
    ts = us := Numeral.Scanner.Stream.Scanned.unique a b

theorem triple (line : Bool) (t : Input) (noEq : t.head?.any (· == '=') = false) :
    read line '>' ('>' :: '>' :: t) = punct ">>>" t := by
  change (if t.head?.any (· == '=') then none else punct ">>>" t) = _
  rw [noEq]
  rfl

theorem cannot_split (line : Bool) (t : Input) :
    read line '>' ('>' :: '>' :: '=' :: t) = none ∧
    read line '<' ('!' :: '-' :: '-' :: t) = none ∧
    read line '*' ('*' :: '=' :: t) = none :=
  ⟨rfl,rfl,rfl⟩

end Lex

def lexAll (s : String) : JsProof.Result Tokens :=
  match Lex.scan (s.utf8ByteSize+1) false (bytes s) with
  | some ts => .ok ts
  | none => reject "syntax" "unsupported operator script"

theorem lexed {s ts} (ok : lexAll s = .ok ts) :
    Lex.Scanned false (bytes s) ts := by
  unfold lexAll at ok
  split at ok
  next h => cases ok; exact Lex.sound h
  next => cases ok

end JsProof.Test262.BinaryScript
