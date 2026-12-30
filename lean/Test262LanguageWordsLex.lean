import Test262DirectiveCall
import Test262RealmNames

/-!
Identifiers use the same maximal ASCII decoding as negative early-error
checks, including four-digit and braced Unicode escapes. Keywords must
be unescaped. A decoded identifier is checked in the Script goal.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LanguageWords
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Input Lexeme)
open Negative.Names (Permitted violation)
open Directive (key number)

structure Spelling where
  text : String
  escaped : Bool
  deriving Repr, Lean.ToExpr

def Spelling.asRole (w : Spelling) (r : Negative.Names.Role) : Negative.Names.Requirement :=
  ⟨r,⟨w.text,w.escaped⟩⟩

def allowed (strict : Bool) (w : Spelling) :=
  (violation strict (w.asRole .binding)).isNone

theorem accepted_iff {strict w} :
    allowed strict w = true ↔ Permitted strict (w.asRole .binding) := by
  constructor
  · intro yes
    unfold allowed violation at yes
    cases ordinary : Negative.Names.reserved (w.asRole .binding).word.text with
    | true => rw [ordinary] at yes;cases yes
    | false =>
      rw [ordinary] at yes
      cases strict with
      | false => exact ⟨ordinary,(fun e => nomatch e),fun e => nomatch e⟩
      | true =>
        cases contextual : Negative.Names.strictWord (w.asRole .binding).word.text with
        | true => rw [contextual] at yes;cases yes
        | false =>
          rw [contextual] at yes
          cases writable : Negative.Names.restricted (w.asRole .binding).word.text with
          | true => rw [writable] at yes;cases yes
          | false => exact ⟨ordinary,fun _ => contextual,fun _ _ => writable⟩
  · intro ok;rw [allowed,ok.accepted];rfl

theorem unescaped (strict : Bool) (w : Spelling) :
    allowed strict w = allowed strict ⟨w.text,false⟩ := rfl

theorem reference {strict w} (bound : Permitted strict (Spelling.asRole w .binding)) :
    Permitted strict (w.asRole .reference) :=
  ⟨bound.ordinary,bound.contextual,fun _ no => nomatch no⟩

structure Token where
  atom : Lexeme
  line : Bool
  escaped : Bool
  deriving Repr, Lean.ToExpr

abbrev Tokens := List Token

def take : List Lexeme → Tokens → Option Tokens
  | [],tail => some tail
  | x::xs,t::ts => if !t.escaped && t.atom = x then take xs ts else none
  | _,_ => none

def name : Tokens → Option (Spelling × Tokens)
  | ⟨.word x,_,esc⟩::t => some (⟨x,esc⟩,t)
  | _ => none

def step (line : Bool) (c : Char) (cs : Input) :
    Option (Runtime.Lex.Part × Bool × Input) := do
  if idStart c || c == '\\' then
    let (w,s) ← Negative.Names.readName c cs
    return (.symbol (.word w.text),w.escaped,s.rest)
  let (p,t) ← WhiteLex.part line c cs
  if let .symbol (.number _) := p then
    guard (!t.head?.any (· == '\\'))
  return (p,false,t)

def emit (line esc : Bool) : Runtime.Lex.Part → Tokens → Tokens
  | .space _,t => t
  | .symbol x,t => ⟨x,line,esc⟩ :: t

def scan : Nat → Bool → Input → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (p,esc,t) ← step line c cs
    return emit line esc p (← scan n p.after t)

inductive Scanned : Bool → Input → Tokens → Prop where
  | done : Scanned line [] []
  | next {p : Runtime.Lex.Part} :
      step line c cs = some (p,esc,t) →
      Scanned p.after t ts → Scanned line (c::cs) (emit line esc p ts)

theorem sound (ok : scan fuel line cs = some ts) : Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases ok
  | succ _ ih =>
    cases cs with
    | nil => cases ok;exact .done
    | cons c cs =>
      obtain ⟨⟨p,esc,t⟩,part,ok⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨more,read,ok⟩ := Assign.bind_some_iff.mp ok
      cases ok
      exact .next part (ih read)

theorem Scanned.deterministic (a : Scanned line cs ts) (b : Scanned line cs us) : ts = us := by
  induction a generalizing us with
  | done => cases b;rfl
  | next read _ ih =>
    cases b with
    | next second rest =>
      have same := Option.some.inj (read.symm.trans second)
      cases same
      rw [ih rest]

def lex (s : String) : JsProof.Result Tokens :=
  match scan ((bytes s).length+1) false (bytes s) with
  | some ts => .ok ts
  | none => JsProof.reject "spelling" "unsupported script token"

theorem scanned {s ts} (ok : lex s = .ok ts) : Scanned false (bytes s) ts := by
  unfold lex at ok
  cases run : scan ((bytes s).length+1) false (bytes s) with
  | none => rw [run] at ok;cases ok
  | some _ => rw [run] at ok;cases ok;exact sound run

end JsProof.Test262.LanguageWords
