import Test262AtomicAgentWorker
import Test262TemplateValuesLex

/-!
Reuse TemplateValues' cooked field, brace stack and source boundaries. Add only the integral BigInt literals needed for the two views.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)

open TemplateValues (Input Section sectionAt sound)
open Runtime.Lex (Part)

def part (line : Bool) (c : Char) (cs : Input) : Option (Part × Input) :=
  match c,cs with
  | '1','n'::more =>
    if more.head?.any idPart then none else some (.symbol (.word "1n"),more)
  | '4','2'::'n'::more =>
    if more.head?.any idPart then none else some (.symbol (.word "42n"),more)
  | _,_ => AtomicAccess.part line c cs

namespace Scanner
open TemplateValues.Scanner (marker emit Stack depth resume)
abbrev ordinary := part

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


/-- The inner Script is tokenized only after substitution, so every
identifier boundary and every comment is determined in the final text. -/
def scanWorker (s : Text) : Option Tokens := do
  guard (s.all fun u => u < 128)
  Numeral.Scanner.Stream.scan part (s.length+1) false (s.map Char.ofNat)

theorem worker_scanned (ok : scanWorker s = some ts) :
    (∀ u ∈ s, u < 128) ∧
    Numeral.Scanner.Stream.Scanned part false (s.map Char.ofNat) ts := by
  obtain ⟨_,valid,run⟩ := unpack ok
  exact ⟨fun u mem => of_decide_eq_true ((Values.checked_all _ _).mp
    (GeneratorMeta.guarded valid) u mem),Numeral.Scanner.Stream.sound run⟩

end JsProof.Test262.AtomicAgent
