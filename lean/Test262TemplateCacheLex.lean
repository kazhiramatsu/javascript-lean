import Test262TemplateCacheIdentity

/-!
The template scanner gains exact !== and < tokens, preserving line breaks,
brace depth and the original head, middle and tail components. Re-enter
the scanner on dynamically compiled code only after validating all units.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCache
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)

open TemplateValues (Input Section sectionAt sound)

namespace Scanner
open Runtime.Lex (Part)
open TemplateValues.Scanner (marker emit Stack depth resume)

def distinct := Lexeme.word "!=="
def less := Lexeme.word "<"

def ordinary (line : Bool) : Char → Input → Option (Part × Input)
  | '!','='::'='::cs => some (.symbol distinct,cs)
  | '<','!'::_ | '<','='::_ | '<','<'::_ => none
  | '<',cs => some (.symbol less,cs)
  | c,cs => TemplateValues.Scanner.ordinary line c cs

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
  | none => JsProof.reject "template-cache" "unsupported template token"

theorem scanned {body ts} (ok : lex body = .ok ts) :
    Scanner.Scanned [] false (bytes body) ts := by
  unfold lex at ok
  dsimp only at ok
  cases run : Scanner.scan ((bytes body).length+1) [] false (bytes body) with
  | none => rw [run] at ok; cases ok
  | some us => rw [run] at ok; cases ok; exact Scanner.scan_sound run


/-- Blank or non-round-trippable input is never silently ignored. -/
def scriptText (r : Reader A) (s : Text) : Option A := do
  guard (s.all (fun n => n < 65536))
  guard ((s.map Char.ofNat).map Char.toNat = s)
  let .ok ts := lex (TemplateValues.Eval.asString s) | none
  let (v,[]) ← r ts | none
  pure v

def Parsed (r : Reader A) (s : Text) (v : A) :=
  Text.Valid s ∧ (s.map Char.ofNat).map Char.toNat = s ∧
  ∃ ts, Scanner.Scanned [] false (bytes (TemplateValues.Eval.asString s)) ts ∧
    r ts = some (v,[])

theorem parsed {r : Reader A} (ok : scriptText r s = some v) : Parsed r s v := by
  obtain ⟨_,units,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  split at ok
  · rename_i ts scan
    obtain ⟨⟨a,t⟩,text,ok⟩ := unpack ok
    cases t with
    | nil =>
      cases ok
      exact ⟨TemplateValues.valid_text (allowed units),allowed same,ts,scanned scan,text⟩
    | cons => cases ok
  · cases ok

end JsProof.Test262.TemplateCache
