import Test262TemplateValuesSection

/-!
Keep a brace-depth stack for nested template substitutions. Comments
and quoted strings are tokenized before considering ordinary braces.
Outside templates the reader only admits explicitly parsed slash tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateValues
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (protect protect_holds Holds)

namespace Scanner
open Runtime.Lex (Part)

/-- The marker words contain a colon, impossible in IdentifierName.
Their payloads remain ordinary UTF-16 strings. -/
def start (head : Bool) := Lexeme.word (if head then "template:head" else "template:tail")
def invalid := Lexeme.word "template:invalid"
def boundary : Stop → Lexeme
  | .final => .word "template:end"
  | .hole => .word "template:hole"

def emit (head line : Bool) (s : Segment) (k : Stop) (rest : Tokens) : Tokens :=
  let cooked := match s.cooked with | none => invalid | some v => Lexeme.str v
  ⟨start head,line⟩ :: ⟨.str s.raw,false⟩ :: ⟨cooked,false⟩ :: ⟨boundary k,false⟩ :: rest

abbrev Stack := List Nat

def resume : Stop → Stack → Stack
  | .final,xs => xs
  | .hole,xs => 0::xs

def depth : Part → Stack → Stack
  | .symbol .lc,n::ns => (n+1)::ns
  | .symbol .rc,(n+1)::ns => n::ns
  | _,s => s

def ordinary (line : Bool) : Char → Input → Option (Part × Input)
  | '/','/'::cs => Runtime.Lex.read false line '/' ('/'::cs)
  | '/','*'::cs => Runtime.Lex.read false line '/' ('*'::cs)
  | '/',cs => some (.symbol (.word "/"),cs)
  | '.','.'::'.'::cs => some (.symbol (.word "..."),cs)
  | c,cs => Runtime.Lex.read false line c cs

def marker : Char → Stack → Option (Bool × Stack)
  | '\u0060',stack => some (true,stack)
  | '}',0::stack => some (false,stack)
  | _,_ => none

def scan : Nat → Stack → Bool → Input → Option Tokens
  | 0,_,_,_ => none
  | _+1,[],_,[] => some []
  | _+1,_::_,_,[] => none
  | n+1,stack,line,c::cs =>
    match marker c stack with
    | some (head,outer) => do
      let (s,k,t) ← sectionAt n cs
      pure (emit head line s k (← scan n (resume k outer) false t))
    | none => do
      let (p,t) ← ordinary line c cs
      pure (p.emit line (← scan n (depth p stack) p.after t))

inductive Scanned : Stack → Bool → Input → Tokens → Prop where
  | endText : Scanned [] line [] []
  | text : marker c stack = some (head,outer) → Section cs s k t →
      Scanned (resume k outer) false t rest →
      Scanned stack line (c::cs) (emit head line s k rest)
  | token {p : Part} : marker c stack = none → ordinary line c cs = some (p,t) →
      Scanned (depth p stack) p.after t rest → Scanned stack line (c::cs) (p.emit line rest)

theorem scan_sound {n stack line cs ts} (ok : scan n stack line cs = some ts) :
    Scanned stack line cs ts := by
  induction n generalizing stack line cs ts with
  | zero => cases ok
  | succ n ih =>
    cases cs with
    | nil =>
      cases stack with
      | nil => cases ok; exact .endText
      | cons => cases ok
    | cons c cs =>
      rw [scan] at ok
      split at ok
      · rename_i head outer mark
        obtain ⟨⟨s,k,t⟩,read,ok⟩ := unpack ok
        obtain ⟨rest,tail,ok⟩ := unpack ok
        cases ok
        exact .text mark (sound read) (ih tail)
      · rename_i mark
        obtain ⟨⟨p,t⟩,step,ok⟩ := unpack ok
        obtain ⟨rest,tail,ok⟩ := unpack ok
        cases ok
        exact .token mark step (ih tail)
end Scanner

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Scanner.scan (cs.length+1) [] false cs with
  | some ts => .ok ts
  | none => JsProof.reject "template" "unsupported template token"

theorem scanned {body ts} (ok : lex body = .ok ts) :
    Scanner.Scanned [] false (bytes body) ts := by
  unfold lex at ok
  dsimp only at ok
  cases run : Scanner.scan ((bytes body).length+1) [] false (bytes body) with
  | none => rw [run] at ok; cases ok
  | some us => rw [run] at ok; cases ok; exact Scanner.scan_sound run

namespace Read

def segment (head : Bool) : Reader (Segment × Stop)
  | ⟨first,_⟩::⟨.str raw,false⟩::⟨cooked,false⟩::⟨boundary,false⟩::rest => do
    guard (first = Scanner.start head)
    let v ← match cooked with
      | .str text => some (some text)
      | _ => if cooked = Scanner.invalid then some none else none
    let k ← if boundary = Scanner.boundary .final then some Stop.final
      else if boundary = Scanner.boundary .hole then some Stop.hole else none
    pure ((⟨v,raw⟩,k),rest)
  | _ => none

theorem emitted (s : Segment) (line : Bool) (k : Stop) (rest : Tokens) (head : Bool) :
    segment head (Scanner.emit head line s k rest) = some ((s,k),rest) := by
  cases s with
  | mk cooked raw => cases cooked <;> cases k <;> cases head <;> rfl

def simple : Reader Text := fun ts => do
  let ((s,.final),t) ← segment true ts | none
  let v ← s.cooked
  pure (v,t)

theorem simple_iff {v t s line} : simple (Scanner.emit true line s .final t) = some (v,t) ↔
    s.cooked = some v := by
  unfold simple
  rw [emitted]
  cases s with
  | mk cooked raw =>
    cases cooked with
    | none => constructor <;> intro ok <;> cases ok
    | some x => constructor <;> intro ok <;> cases ok <;> rfl

end Read

end JsProof.Test262.TemplateValues
