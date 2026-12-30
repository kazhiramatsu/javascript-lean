import Test262TailPositionTerm

/-!
Extend the deterministic runtime scanner by four operator spellings that cannot be ordinary identifiers. Longer compound punctuators are rejected. Whitespace and line terminators continue through comments and restricted productions unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TailPosition
open GeneratorMeta (V key num ascii)
open Objects (Object)
open TemplateTail (Stack Label Within limit)
open CallTail (Context Transfer)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take start finish)

namespace Lex
open JsProof.Test262.Runtime.Lex (Part)

def read (line : Bool) (c : Char) (cs : List Char) : Option (Part × List Char) :=
  match c,cs with
  | '?','?'::'='::_ | '|','|'::'='::_ | '<','='::_ | '<','<'::_ | '<','!'::_ => none
  | '?','?'::t => some (.symbol (.word "??"),t)
  | '?','.'::_ => none
  | '?',t => some (.symbol (.word "?"),t)
  | '|','|'::t => some (.symbol (.word "||"),t)
  | '<',t => some (.symbol (.word "<"),t)
  | _,_ => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | fuel+1,line,c::cs => do
    let (p,more) ← read line c cs
    let rest ← scan fuel p.after more
    return p.emit line rest

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | next {p : Part} : read line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c::cs) (p.emit line ts)

theorem sound (ok : scan fuel line cs = some ts) : Scanned line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases ok
  | succ fuel ih =>
    cases cs with
    | nil => cases ok; exact .done
    | cons c cs =>
      obtain ⟨⟨p,t⟩,first,rest⟩ := Objects.Assign.bind_some_iff.mp ok
      obtain ⟨_,seen,yes⟩ := Objects.Assign.bind_some_iff.mp rest
      cases yes
      exact .next first (ih seen)

theorem Scanned.unique (a : Scanned line cs ts) (b : Scanned line cs us) : ts = us := by
  induction a generalizing us with
  | done => cases b; rfl
  | next step _ ih =>
    cases b with
    | next first rest =>
      cases Option.some.inj (step.symm.trans first)
      rw [ih rest]

end Lex

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match Lex.scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => reject "tail-position" "outside the admitted tail position grammar"

theorem lexical (ok : lex body = .ok ts) : Lex.Scanned false (bytes body) ts := by
  unfold lex at ok
  dsimp only at ok
  cases seen : Lex.scan ((bytes body).length+1) false (bytes body) with
  | none => rw [seen] at ok; cases ok
  | some us => rw [seen] at ok; cases ok; exact Lex.sound seen

end JsProof.Test262.TailPosition
