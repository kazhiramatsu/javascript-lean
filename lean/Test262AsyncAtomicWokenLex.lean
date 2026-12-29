import Test262AsyncAtomicWokenTrace

/-!
Recognize the strict less-than operator and the pinned huge timeout. Retain cooked template segments and the exact spelling of all interpolated numbers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWoken
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AtomicWaitGate (Layout)
open AsyncAtomicExpiry (expired)

open AsyncAtomicWake (Sample Clock Measured)
open AsyncAtomicRace (Place accepted schedule project sent pending clear)
open AsyncAtomicExpiry (fire signal expires)
open AsyncAtomicNotify (WaitState add)


open TemplateValues (Input Section sectionAt sound)
open Runtime.Lex (Part)

def part (line : Bool) (c : Char) (cs : Input) : Option (Part × Input) :=
  match c,cs with
  | '<','<'::_ | '<','='::_ | '<','!'::_ => none
  | '<',_ => some (.symbol (.word "<"),cs)
  | _,_ => AtomicAgent.part line c cs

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


open TemplateValues.Read (segment)

def substText : String → Option Text
  | "RUNNING" => some (ascii "1")
  | "TIMEOUT" => some (ascii "10000")
  | _ => none

theorem expandedDigits :
    NumberText.render (.ofNat 1) = substText "RUNNING" ∧
    NumberText.render limit = substText "TIMEOUT" :=
  ⟨AtomicAgent.substitutions.1,by kernel_rfl⟩

def expand : Nat → Bool → Read Text
  | 0,_,_ => none
  | n+1,head,t => do
    let ((s,stop),tail) ← segment head t
    let chunk ← s.cooked
    match stop with
    | .final => pure (chunk,tail)
    | .hole =>
      let ⟨.word name,_⟩::tail := tail | none
      let value ← substText name
      let (more,rest) ← expand n false tail
      pure (chunk ++ (value ++ more),rest)

inductive Expanded : Bool → Tokens → Text → Tokens → Prop where
  | done : segment head t = some ((s,.final),rest) → s.cooked = some chunk →
      Expanded head t chunk rest
  | next : segment head t = some ((s,.hole),⟨.word name,line⟩::tail) →
      s.cooked = some chunk → substText name = some value →
      Expanded false tail more rest →
      Expanded head t (chunk ++ (value ++ more)) rest

theorem expanded (ok : expand fuel head t = some (code,rest)) :
    Expanded head t code rest := by
  induction fuel generalizing head t code rest with
  | zero => cases ok
  | succ fuel ih =>
    rw [expand] at ok
    obtain ⟨⟨⟨s,k⟩,tail⟩,step,ok⟩ := unpack ok
    obtain ⟨chunk,cooked,ok⟩ := unpack ok
    cases k with
    | final => cases ok; exact .done step cooked
    | hole =>
      dsimp only at ok
      split at ok
      next name line tail =>
        obtain ⟨value,bind,ok⟩ := unpack ok
        obtain ⟨⟨more,remaining⟩,nested,ok⟩ := unpack ok
        cases ok
        exact .next step cooked bind (ih nested)
      next => cases ok

end JsProof.Test262.AsyncAtomicWoken
