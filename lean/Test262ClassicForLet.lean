import Test262ClassicForLetEffects
import Test262ForOfScopeTerms

/-!
Require a real line terminator before the separate block or x assignment. No declaration is introduced by a bare let IdentifierReference. The array expression form starts with a bracket rather than let plus bracket.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForLet
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open ForOf (semi Scalar Exit)
open ForOf.Lexical (sameValue)
open ClassicForDeep (Cell)

def lex := AsyncFromSync.lexAll

inductive EmptyHead where
  | counted | whileLoop
  deriving Lean.ToExpr

def EmptyHead.header : EmptyHead → List Lexeme
  | .counted => [.word "for",.lp,.semi,.word "false",.semi,.rp]
  | .whileLoop => [.word "while",.lp,.word "false",.rp]

def EmptyHead.machine (head : EmptyHead) (body : Cell → Exit × Cell) : ClassicFor.Loop Cell :=
  match head with
  | .counted => cold body
  | .whileLoop => ⟨ClassicFor.skip,ClassicFor.skip,fun s => (.ok (.primitive (.flag false)),s),
      body,ClassicFor.skip⟩

theorem stops (head : EmptyHead) (body : Cell → Exit × Cell) (s : Cell) :
    ClassicFor.Execution (head.machine body) [] 1 s ⟨.test,.normal (some .undef),s⟩ := by
  cases head <;> exact never body s

inductive Program where
  | named (bs : List Block)
  | asi (head : EmptyHead) (afterLine : Option Scalar)
  deriving Lean.ToExpr

def set (name : String) (ts : Tokens) : Option (Scalar × Tokens) := do
  let (v,ts) ← Completions.literal (← take [.word name,.eq] ts)
  pure (v,← semi ts)

def start (ts : Tokens) : Option (Scalar × Tokens) := do
  let (v,ts) ← set "let" ts
  pure (v,← take [.word "for",.lp] ts)

def finish (msg : String) (e : Head) (v : Scalar) (ts : Tokens) : Option (Block × Tokens) := do
  let ts ← take [.semi,.semi,.rp,.word "break",.semi] ts
  let (answer,ts) ← sameValue [.word "let"] (some msg) ts
  pure (⟨v,e,answer⟩,ts)

def named (ts : Tokens) : Option Program := do
  let (v,ts) ← start (← take [.word "var",.word "let",.semi] ts)
  let (first,ts) ← finish "IdentifierReference" .identifier v (← take [.word "let"] ts)
  let (old,ts) ← start ts
  let (next,ts) ← Completions.literal (← take [.word "let",.eq] ts)
  let (second,ts) ← finish "AssignmentExpression" (.assign next) old ts
  let (value,ts) ← start ts
  let ts ← take [.lb,.word "let",.rb,.lb,.number 0,.rb] ts
  let (third,[]) ← finish "MemberExpression" .member value ts | none
  pure (.named [first,second,third])

def asi (head : EmptyHead) (ts : Tokens) : Option Program := do
  let ts ← take (head.header ++ [Lexeme.word "let"]) ts
  let some token := ts.head? | none
  guard token.line
  if let some [] := take [.lc,.rc] ts then pure (.asi head none)
  else
    let (v,[]) ← set "x" ts | none
    pure (.asi head (some v))

def parse (ts : Tokens) : Option Program := named ts <|> asi .counted ts <|> asi .whileLoop ts

def check : Program → Bool
  | .named bs => bs.all Block.agrees
  | .asi _ none => true
  | .asi _ (some v) => decide (Cell.missing.put false v = some (after (some v)).2)

def Follows : Option Scalar → Prop
  | none => after none = (.undef,.missing)
  | some v => Cell.missing.put false v = some (after (some v)).2 ∧
      after (some v) = (v,.own true v)

inductive Observed : Program → Prop
  | named : Runs .undef bs (finalValue .undef bs) → Observed (.named bs)
  | asi {head : EmptyHead} : (∀ (body : Cell → Exit × Cell) (s : Cell),
      ClassicFor.Execution (head.machine body) [] 1 s ⟨.test,.normal (some .undef),s⟩) →
      Follows trailing → Observed (.asi head trailing)

theorem check_iff {p : Program} : check p = true ↔ Observed p := by
  cases p with
  | named bs =>
    exact ⟨fun h => .named ((runs_iff _).mp h),fun h => by cases h with
      | named proof => exact (runs_iff _).mpr proof⟩
  | asi head trailing =>
    cases trailing with
    | none => exact ⟨fun _ => .asi (stops head) rfl,fun _ => rfl⟩
    | some v => exact ⟨fun _ => .asi (stops head) ⟨(global_write v).1,rfl⟩,
        fun _ => decide_eq_true (global_write v).1⟩

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨mode,ts,p,toks,parsed,result⟩ := ok
  exact ⟨mode,ts,p,toks,parsed,check_iff.mpr result⟩

theorem no_strict (src) : ¬Pass true src := fun h => nomatch h.1

end JsProof.Test262.ClassicForLet
