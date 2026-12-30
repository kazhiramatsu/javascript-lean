import Test262HashbangFunctionRealm

/-!
Only this closed, ordered constructor array and four checked arrow callbacks are allowed. All four template messages must read ctor.name followed by the proper cooked suffix. Missing punctuation, a wrong constructor, or a different callback body rejects the loop.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HashbangFunction
open JsProof.Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open GeneratorMeta (ascii key str fn hidden)
open JsProof.Objects
open JsProof.Objects.Assign (bind_some_iff)
open JsProof.Objects.DynamicFunction (Action Source Prepared prepare_iff)

abbrev Program := Arguments
abbrev lex := TemplateValues.lex

def bindConstructor (kind : Kind) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word kind.name,.eq,.lp] ts
  let t ← match kind with
    | .asyncFn | .asyncGenerator => AsyncFromSync.start "async" t
    | .generator => some t
    | .ordinary => none
  let t ← take [.word "function"] t
  let t ← match kind with
    | .generator | .asyncGenerator => take [.star] t
    | _ => some t
  take [.lp,.rp,.lc,.rc,.rp,.dot,.word "constructor",.semi] t

def header (ts : Tokens) : Option Tokens := do
  let t ← bindConstructor .asyncFn ts
  let t ← bindConstructor .generator t
  let t ← bindConstructor .asyncGenerator t
  let t ← take [.word "for",.lp,.word "const",.word "ctor",.word "of",.lb] t
  let t ← take (kinds.flatMap fun k => [.word k.name,.comma]) t
  take [.rb,.rp,.lc] t

def message (m : Mode) (s : Slot) (ts : Tokens) : Option Tokens := do
  let ((⟨some [],_⟩,.hole),t) ← TemplateValues.Read.segment true ts | none
  let t ← take [.word "ctor",.dot,.word "name"] t
  let ((⟨some suffix,_⟩,.final),t) ← TemplateValues.Read.segment false t | none
  guard (suffix = ascii (label m s))
  pure t

def assertion (m : Mode) (s : Slot) (ts : Tokens) : Option (Text × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "SyntaxError",.comma,.lp,.rp] ts
  let t ← take [.arrow] (← AsyncFromSync.tight t)
  let t ← match m with
    | .call => some t
    | .construct => take [.word "new"] t
  let (arg,t) ← textToken (← take [.word "ctor",.lp] t)
  let t ← match s with
    | .params => take [.comma,.str []] t
    | .body => some t
  let t ← message m s (← take [.rp,.comma] t)
  return (arg,← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← assertion .call .params (← header ts)
  let (b,t) ← assertion .call .body t
  let (c,t) ← assertion .construct .params t
  let (d,t) ← assertion .construct .body t
  let [] ← take [.rc] t | none
  return ⟨a,b,c,d⟩

def Observed (_strict : Bool) (p : Program) : Prop :=
  approved p = true ∧ CheckedAll p (trace p) ∧ (trace p).length = 16 ∧
    ∀ k m s, Checked p k m s

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p :=
  ⟨ok,checkedAll ok,length _,each ok⟩


def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    TemplateValues.Scanner.Scanned [] false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,TemplateValues.scanned scan,parsed,run.1⟩

end JsProof.Test262.HashbangFunction
