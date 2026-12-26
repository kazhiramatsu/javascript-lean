import Test262Source

/-! A narrow extension of the Script lexer. The underlying token kinds
`question` and `gt` represent only arrow and assignment in this profile.
Original unquoted question marks and greater-than signs are rejected.
Rewriting retains byte positions. Strings are scanned as complete units,
with no rewriting inside a quoted literal. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Arrow
open Values

abbrev Tokens := Source.Tokens

private def rewrite : Nat → List Char → List Char → Option String
  | _, [], acc => some (String.ofList acc.reverse)
  | 0, _ :: _, _ => none
  | n+1, '=' :: '>' :: rest, acc => rewrite n rest (' ' :: '?' :: acc)
  | n+1, '=' :: rest, acc => rewrite n rest ('>' :: acc)
  | _+1, '?' :: _, _ | _+1, '>' :: _, _ => none
  | n+1, c :: rest, acc => do
    if c = '\'' ∨ c = '"' then
      let (_,tail) ← Text.quoted c rest
      let part := rest.take (rest.length - tail.length)
      rewrite n tail (part.reverse ++ c :: acc)
    else rewrite n rest (c :: acc)

def prepare (body : String) : Option String := do
  let input := bytes body
  guard (input.all (fun c => c.toNat < 128))
  rewrite input.length input []

-- ArrowParameters [no LineTerminator here] => ConciseBody.
def adjacent (t : Source.Token) : Bool :=
  match t.kind with
  | .question => !t.line
  | _ => true

def lexAll (body : String) : Result Tokens :=
  match prepare body with
  | none => reject "syntax" "unsupported arrow script"
  | some transformed =>
    match Source.lexAll transformed with
    | .error err => .error err
    | .ok ts => if ts.all adjacent then .ok ts else reject "syntax" "line break before an arrow"

theorem checked {body : String} {ts : Tokens} (ok : lexAll body = .ok ts) :
    ∃ transformed, prepare body = some transformed ∧
      Source.lexAll transformed = .ok ts ∧ ts.all adjacent = true := by
  unfold lexAll at ok
  cases prep : prepare body with
  | none => rw [prep] at ok; cases ok
  | some transformed =>
    simp only [prep] at ok
    cases tokens : Source.lexAll transformed with
    | error err => simp only [tokens] at ok; cases ok
    | ok toks =>
      simp only [tokens] at ok
      cases good : toks.all adjacent with
      | false => simp only [good] at ok; cases ok
      | true => simp only [good] at ok; cases ok; exact ⟨_,rfl,tokens,good⟩

def Lexed (strict : Bool) (effective : String) (ts : Tokens) : Prop :=
  ∃ header body, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ lexAll body = .ok ts

theorem lexed {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (strict : Bool) :
    Lexed strict (script strict src) ts :=
  ⟨header,body,congrArg (script strict) bind,comment,tokens⟩

end JsProof.Test262.Arrow
