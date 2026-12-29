import Test262Uint8LimitProgram

/-!
Exact two-hole primitive string messages with no escaped syntax or extra expressions. A hexadecimal literal is admitted only with two digits immediately followed by its separating comma.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Limit
open JsProof.Values JsProof.Objects JsProof.Objects.Uint8Text JsProof.Test262.Uint8Store
open JsProof.Objects.Buffers.Move JsProof.Objects.DataViews
open Uint8Decode (Request Called)

open JsProof.Test262.Runtime (Lexeme Tokens)
open Uint8Store.Read (Parts str take bind text number octet same allocate throwsSyntax)

inductive Label where
  | reject | read | write | at0 | at1 | at2
  deriving Repr, DecidableEq, Lean.ToExpr

def Label.first : Label → String
  | .reject => "\""
  | .read => "Read for \""
  | .write => "Write for \""
  | .at0 => "Index=0 for \""
  | .at1 => "Index=1 for \""
  | .at2 => "Index=2 for \""

def Label.center : Label → String
  | .reject => "\" is rejected with lastChunkHandling=\""
  | _ => "\" with lastChunkHandling=\""

def Label.literal (label : Label) (name : String) :=
  "`" ++ label.first ++ "${" ++ name ++ "}" ++ label.center ++
    "${lastChunkHandling}\"`"

def Label.args (label : Label) (value mode : Text) :=
  BufferSlots.Read.ascii label.first ++ value ++ BufferSlots.Read.ascii label.center ++ mode ++ [34]

theorem Label.bounded (label : Label) {value : Text} (small : value.length ≤ 2^32) (mode : Text)
    (short : mode.length ≤ 2^32) : (label.args value mode).length < 2^53 := by
  rw [Label.args,List.length_append,List.length_append,List.length_append,List.length_append]
  have head : (BufferSlots.Read.ascii label.first).length ≤ 64 := by cases label <;> decide
  have center : (BufferSlots.Read.ascii label.center).length ≤ 64 := by cases label <;> decide
  have bound := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add head small) center) short
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right bound 1) (by decide)

def templates :=
  [Label.reject.literal "invalid",Label.read.literal "string",Label.write.literal "string"] ++
  [Label.read,.write,.at0,.at1,.at2].map (fun label => label.literal "valid")

open JsProof.Test262.Runtime.Lex (Part)

/-- An internal word beginning with a backtick cannot be produced by
the ordinary identifier scanner. The full template delimiters and both
expression names must match, even though only diagnostics use the text. -/
def message (cs : List Char) : List String → Option (Part × List Char)
  | [] => none
  | label::labels =>
    match Negative.Header.takeText label cs with
    | some rest => some (.symbol (.word label),rest)
    | none => message cs labels

def single (line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) :=
  match c,cs with
  | '`',_ => message (c::cs) templates
  | '0','x'::a::b::','::rest => do
    let n ← RegExpEscape.readByte a.toNat b.toNat
    pure (.symbol (.number n),','::rest)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    let (p,t) ← single line c cs
    let rest ← scan fuel p.after t
    return p.emit line rest

inductive Scanned : Bool → List Char → Tokens → Prop where
  | nil : Scanned line [] []
  | next : single line c cs = some (p,t) → Scanned p.after t ts →
      Scanned line (c::cs) (p.emit line ts)

theorem scan_sound (ok : scan fuel line cs = some ts) : Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases ok
  | succ n ih =>
    cases cs with
    | nil => cases ok; exact .nil
    | cons c cs =>
      rw [scan] at ok
      obtain ⟨⟨p,u⟩,read,tail⟩ := GeneratorMeta.unpack ok
      obtain ⟨rest,seen,done⟩ := GeneratorMeta.unpack tail
      cases done
      exact .next read (ih seen)

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "uint8-limit" "unsupported token"

theorem lexed (ok : lex body = .ok ts) : Scanned false (bytes body) ts := by
  unfold lex at ok
  dsimp only at ok
  split at ok
  next read => cases ok; exact scan_sound read
  next => cases ok

end JsProof.Test262.Uint8Limit
