import Test262LanguageWordsProgram
import Test262StaticArrowRun

/-!
Only the repeated var and four independent block declarations allow the
sloppy-only name group. Every declaration and assertion is consumed.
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

def initializer (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_,false⟩ :: t ← take [.eq] ts | none
  return (n,← take [.semi] t)

def check (x : String) (ts : Tokens) : Option Nat := do
  let ⟨.number n,_,false⟩ :: t ←
    take [.word "assert",.dot,.word "sameValue",.lp,.word x,.comma] ts | none
  let [] ← take [.comma,.str ((bytes x).map Char.toNat),.rp,.semi] t | none
  return n

def named (x : String) (esc : Bool) (ts : Tokens) : Option (Nat × Tokens) := do
  let (w,t) ← name ts
  guard (w.text = x && w.escaped == esc)
  initializer t

def localBlock (x : String) (how : String) (esc : Bool) (ts : Tokens) :
    Option (Nat × Tokens) := do
  let (v,t) ← named x esc (← take [.lc,.word how] ts)
  return (v,← take [.rc] t)

def aliases (x : String) (a : Nat) (ts : Tokens) : Option Program := do
  let (b,t) ← named x true (← take [.word "var"] ts)
  let (c,t) ← localBlock x "let" false t
  let (d,t) ← localBlock x "let" true t
  let (e,t) ← localBlock x "const" false t
  let (f,[]) ← localBlock x "const" true t | none
  return .shadow x a b c d e f

def parse (ts : Tokens) : Option Program := do
  let (w,t) ← name (← take [.word "var"] ts)
  guard (!w.escaped)
  if let some [] := take [.semi] t then return .single w none none
  let (a,t) ← initializer t
  if t.isEmpty then return .single w (some a) none
  if let some n := check w.text t then return .single w (some a) (some n)
  aliases w.text a t

def lastSlot : Program → Option Objects.Value
  | .single _ _ (some _) => some .undef
  | _ => none

def scriptResult (mode : Bool) (p : Program) :=
  StaticArrow.finishScript (StaticArrow.appendValue (StaticArrow.directive mode)
    (.normal (lastSlot p)))

theorem completion (mode : Bool) (p : Program) :
    scriptResult mode p = .normal (if (lastSlot p).isSome then .undef
      else StaticArrow.expected mode) := by
  cases p with
  | shadow => cases mode <;> rfl
  | single _ _ check => cases mode <;> cases check <;> rfl

def Pass (sloppy strict : Bool) (source : String) :=
  (sloppy = true → strict = false) ∧
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed sloppy p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved false p = true) (strict : Bool) :
    Pass false strict (script strict raw) :=
  ⟨(fun e => nomatch e),ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem sloppyVerified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved true p = true) :
    Pass true false (script false raw) :=
  ⟨fun _ => rfl,ts,p,lexedWith lex bind comment tokens false,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass sloppy strict src) :
    (sloppy = true → strict = false) ∧
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved sloppy p = true := by
  obtain ⟨mode,ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨mode,h,b,ts,p,join,head,scanned scan,parsed,approved_iff.mpr run⟩

theorem no_injected_strict (s : String) : ¬ Pass true true s :=
  fun e => nomatch e.1 rfl

end JsProof.Test262.LanguageWords
