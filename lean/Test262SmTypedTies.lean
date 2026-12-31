import Test262SmTypedTiesRun

/-!
Retain both callback expressions and every assertion. An unrestricted arrow, a line break before its arrow, a cross-read of a different array or code after the final check prevents admission.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedTies
open Objects
open Values (Number Datum)
open GeneratorMeta (num V unpack repack guarded)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take)
open TypedArrays.Order (Allowed Query Access compareAll InOrder)
open ByteConversions (Column atIndex)
open DataViews (Admits History Update)
open TypedArrayStates (target)

open SmTypedBridge (w built Exact exactColumn exact_iff populate)
open TypedSort (Opens Completes snap)
open SmTypedInput (layout width)
open AsyncFromSync (tight numberToken)

abbrev lex := SmGeneratorSyntax.lex
abbrev piece := SmGeneratorSyntax.piece
abbrev scheme := SmGeneratorSyntax.scheme

structure Program where
  a : Row
  b : Row
  deriving Lean.ToExpr

def expect (name : String) (i : Nat) (t : Tokens) : Option (Datum × Tokens) := do
  let (expected,t) ← numberToken (← take [.word "assert",.dot,.word "sameValue",.lp,.word name,
    .lb,.number i,.rb,.comma] t)
  pure (.number (.ofNat expected),← take [.rp,.semi] t)

def callback : Tokens → Option (Body × Tokens)
  | ⟨.number 0,_⟩::t => some (.zero,t)
  | ⟨.word "NaN",_⟩::t => some (.nan,t)
  | _ => none

def read (name : String) (ts : Tokens) : Option (Row × Tokens) := do
  let t ← take [.word "let",.word name,.eq,.word "new"] ts
  let (xs,t) ← SmTypedBridge.literals t
  let t ← tight (← take [.dot,.word "sort",.lp,.lp,.rp] t)
  let (b,t) ← callback (← take [.arrow] t)
  let (first,t) ← expect name 0 (← take [.rp,.semi] t)
  let (second,t) ← expect name 1 t
  pure (⟨xs,b,first,second⟩,t)

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← read "ta" ts
  let (b,[]) ← read "tb" t | none
  pure ⟨a,b⟩

def approved (p : Program) := check p.a && check p.b

def Runs (p : Program) := Verified p.a ∧ Verified p.b

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Runs,Bool.and_eq_true,check_iff,check_iff]

/-- The two results agree for equal input columns, even for distinct
comparison schedules and opposite byte orders. -/
theorem Runs.sameOrder (ok : Runs p) (eq : p.a.source = p.b.source) (one two : Bool) :
    ∃ s t u v, Executed p.a one s t ∧ Executed p.b two u v ∧
      ∀ xs ys o r, Completes (w p.a.source) one .zero p.a.source xs s t o →
        Completes (w p.b.source) two .zero p.b.source ys u v r → xs = ys := by
  obtain ⟨s,t,first⟩ := ok.1.run one
  obtain ⟨u,v,second⟩ := ok.2.run two
  exact ⟨s,t,u,v,first,second,fun _ _ _ _ a b =>
    (first.anyResult a).2.trans (eq.trans (second.anyResult b).2.symm)⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedTies
