import Test262AnnexEscapeCall

/-!
Parse every input and expected literal separately. A third message is optional and must be a string. No empty assertion list or unconsumed tail is accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEscape
open JsProof.Values (Text)
open JsProof.Objects
open GeneratorMeta (key fn hidden num str V)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)

structure Sample where
  input : Text
  output : Text
  deriving Repr, Lean.ToExpr

inductive Program where
  | checks (k : Native) (first : Sample) (rest : List Sample)
  | fixed (input : Text)
  deriving Repr, Lean.ToExpr

abbrev lex := AsyncFromSync.lexAll

def sample (k : Native) (ts : Tokens) : Option (Sample × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word k.name,.lp] ts
  let (s,ts) ← textToken ts
  let (t,ts) ← textToken (← take [.rp,.comma] ts)
  let ts ← match take [.comma] ts with
    | none => pure ts
    | some more => Prod.snd <$> textToken more
  pure (⟨s,t⟩,← take [.rp,.semi] ts)

def rows (k : Native) : Nat → Tokens → Option (List Sample)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,t::ts => do
    let (x,ts) ← sample k (t::ts)
    pure (x::(← rows k n ts))

def literal (k : Native) (ts : Tokens) : Option Program := do
  let (first,ts) ← sample k ts
  pure (.checks k first (← rows k 100 ts))

def fixed (ts : Tokens) : Option Program := do
  let (input,ts) ← textToken (← take [.word "var",.word "passthrough",.eq] ts)
  let [] ← take [.semi,.word "assert",.dot,.word "sameValue",.lp,.word "escape",.lp,
    .word "passthrough",.rp,.comma,.word "passthrough",.rp,.semi] ts | none
  pure (.fixed input)

def parse (ts : Tokens) :=
  literal .encode ts <|> literal .decode ts <|> fixed ts

def Sample.ok (k : Native) (r : Sample) := check k r.input r.output

inductive All (k : Native) : List Sample → Prop where
  | nil : All k []
  | cons {r : Sample} (call : Call k r.input r.output) (tail : All k rs) : All k (r::rs)

theorem all_iff {k rs} : List.all rs (Sample.ok k) = true ↔ All k rs := by
  induction rs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true,Sample.ok,check_iff,ih]
    constructor
    · exact fun h => .cons h.1 h.2
    · intro h
      cases h with | cons a b => exact ⟨a,b⟩

theorem All.each {k rs r} (ok : All k rs) (here : r ∈ rs) : Call k r.input r.output := by
  induction ok with
  | nil => cases here
  | cons h t ih =>
    cases here with
    | head => exact h
    | tail _ rest => exact ih rest

end JsProof.Test262.AnnexEscape
