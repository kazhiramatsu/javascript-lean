import Test262AsyncFromSyncSyntax

/-!
A single less-than test is the only extra token for the classical loop. Reject maximal-munch neighbors and HTML open comment starts. Slash comments and line restrictions stay with Runtime.Lex.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingAborted
open Values

abbrev Tokens := Runtime.Tokens
namespace Lex
open JsProof.Test262.Runtime.Lex (Part)

def read (line : Bool) : Char → List Char → Option (Part × List Char)
  | '<','='::_ | '<','<'::_ | '<','!'::_ => none
  | '<',tail => some (.symbol (.word "<"),tail)
  | c,tail => Runtime.Lex.read false line c tail

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (part,tail) ← read line c cs
    return part.emit line (← scan n part.after tail)

inductive Consumed : Bool → List Char → Tokens → Prop where
  | done : Consumed line [] []
  | next {part : Part} : read line c cs = some (part,tail) →
      Consumed part.after tail tokens → Consumed line (c::cs) (part.emit line tokens)

theorem scanned {n line raw ts} (ok : scan n line raw = some ts) : Consumed line raw ts := by
  induction n generalizing line raw ts with
  | zero => cases ok
  | succ n ih =>
    cases raw with
    | nil => cases ok; exact .done
    | cons c cs =>
      rw [scan] at ok
      cases first : read line c cs with
      | none => rw [first] at ok; cases ok
      | some pair =>
        obtain ⟨part,tail⟩ := pair
        rw [first] at ok
        cases more : scan n part.after tail with
        | none => simp [more] at ok
        | some tokens =>
          simp [more] at ok
          subst ts
          exact .next first (ih more)

end Lex

def lexAll (body : String) : JsProof.Result Tokens :=
  let raw := bytes body
  match Lex.scan (raw.length+1) false raw with
  | some t => .ok t
  | none => JsProof.reject "using-loop" "unsupported declaration or loop token"

theorem consumed {body ts} (ok : lexAll body = .ok ts) : Lex.Consumed false (bytes body) ts := by
  unfold lexAll at ok
  dsimp only at ok
  cases r : Lex.scan ((bytes body).length+1) false (bytes body) with
  | none => rw [r] at ok; cases ok
  | some tokens => rw [r] at ok; cases ok; exact Lex.scanned r

end JsProof.Test262.UsingAborted
