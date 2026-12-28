import Test262WhileAbruptRead
import Test262ClassicForUpdateRead

/-!
Decode each direct eval argument from its own UTF-16 string, require exact ASCII round trip and scan it independently. Only end-of-input licenses a missing trailing semicolon. Postfix operators cannot begin a separate line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileEval
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Test262.Runtime.Lex (Part)
open JsProof.Values (Text)
open GeneratorMeta (unpack)
open AsyncFromSync (take tight textToken)
open ClassicForUpdate (piece tokenize)
open WhileLoop (Order)
open ScopeEval.Inner (code)

def lex := ForInGuard.lex

inductive Scanned : Bool → List Char → Tokens → Prop where
  | done : Scanned line [] []
  | next {p : Part} : piece line c cs = some (p,more) →
      Scanned p.after more ts → Scanned line (c :: cs) (p.emit line ts)

theorem scanned {n line cs ts} (ok : tokenize n line cs = some ts) : Scanned line cs ts := by
  induction n generalizing line cs ts with
  | zero => cases ok
  | succ n ih =>
    cases cs with
    | nil => cases ok; exact .done
    | cons c cs =>
      rw [tokenize] at ok
      obtain ⟨⟨p,tail⟩,head,ok⟩ := unpack ok
      obtain ⟨us,more,ok⟩ := unpack ok
      cases ok
      exact .next head (ih more)

theorem Scanned.unique {line cs ts us} (x : Scanned line cs ts) (y : Scanned line cs us) :
    ts = us := by
  induction x generalizing us with
  | done => cases y; rfl
  | next a _ ih =>
    cases y with
    | next b z =>
      cases Option.some.inj (a.symm.trans b)
      rw [ih z]

def decode (s : Text) : Option Tokens := do
  guard (s.all (fun n => n < 128))
  guard ((code s).map Char.toNat = s)
  tokenize (s.length+1) false (code s)

def direct (ts : Tokens) : Option (Tokens × Tokens) := do
  let (s,rest) ← textToken (← take [.word "eval",.lp] ts)
  let input ← decode s
  pure (input,← take [.rp] rest)

theorem complete {ts input tail} (ok : direct ts = some (input,tail)) :
    ∃ s rest, (take [.word "eval",.lp] ts >>= textToken) = some (s,rest) ∧
    take [.rp] rest = some tail ∧ (code s).map Char.toNat = s ∧ Scanned false (code s) input := by
  obtain ⟨_,entry,ok⟩ := unpack ok
  obtain ⟨⟨s,rest⟩,arg,ok⟩ := unpack ok
  obtain ⟨input,decoded,ok⟩ := unpack ok
  obtain ⟨_,close,ok⟩ := unpack ok
  cases ok
  obtain ⟨_,_,decoded⟩ := unpack decoded
  obtain ⟨_,same,decoded⟩ := unpack decoded
  exact ⟨s,rest,by rw [entry];exact arg,close,ScopeEval.allowed same,scanned decoded⟩

def endScript : Tokens → Bool
  | [] | [⟨.semi,_⟩] => true
  | _ => false

def closed {A B : Type} (guardExpr : Tokens → Option (A × Tokens))
    (body : Tokens → Option (B × Tokens)) (ts : Tokens) : Option (Order × A × B) := do
  if let some ts := take [.word "do"] ts then
    let (b,ts) ← body ts
    let (g,ts) ← guardExpr (← take [.word "while",.lp] ts)
    guard (endScript (← take [.rp] ts))
    pure (.post,g,b)
  else
    let (g,ts) ← guardExpr (← take [.word "while",.lp] ts)
    let (b,ts) ← body (← take [.rp] ts)
    guard (endScript ts)
    pure (.pre,g,b)

def increment (name : String) (ts : Tokens) : Option Tokens := do
  take [.increment] (← tight (← take [.word name] ts))

def inner (ts : Tokens) : Option (Unit × Tokens) := do
  let (input,ts) ← direct ts
  guard (endScript (← increment "__condition" input))
  pure ((),← take [.semi] ts)

theorem inner_complete {ts rest} (ok : inner ts = some ((),rest)) :
    ∃ input suffix done,
    direct ts = some (input,suffix) ∧ increment "__condition" input = some done ∧
    endScript done = true ∧ take [.semi] suffix = some rest := by
  obtain ⟨⟨input,tail⟩,parsed,ok⟩ := unpack ok
  obtain ⟨ending,inc,ok⟩ := unpack ok
  obtain ⟨_,done,ok⟩ := unpack ok
  obtain ⟨_,semi,ok⟩ := unpack ok
  cases ok
  exact ⟨input,tail,ending,parsed,inc,GeneratorMeta.guarded done,semi⟩

end JsProof.Test262.WhileEval
