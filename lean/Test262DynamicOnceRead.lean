import Test262DynamicOnceBody
import Test262DynamicReuseRead

/-!
Consume the complete Promise.all, async arrow, two serial awaits, assertion and observer. All four string specifiers must be identical. The counter increment must remain on the same line as its operand. The property used by typeof, both writes and the assertion is one fresh global key, disjoint from all var bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicOnce
open Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (take sameLine)
open DynamicSyntax.Read (arrow)
open DynamicReuse.Read (literal message)

def acquire (ts : Tokens) := take [.word "var",.word "global",.eq,.word "fnGlobalObject",
  .lp,.rp,.semi] ts

def condition (t : Tokens) : Option (String × Tokens) := do
  let ⟨.word k,_⟩ :: t ← take [.word "typeof",.word "global",.dot] t | none
  return (k,← take [.same,.str (DynamicActive.Intrinsic.ascii "undefined")] t)

def increment (k : String) (t : Tokens) : Option Tokens := do
  let t ← take [.rp,.lc,.word "global",.dot,.word k,.eq,.number 0,.semi,.rc,
    .word "global",.dot,.word k] t
  guard (sameLine t)
  take [.increment,.semi] t

def prelude (mode : Profile) (ts : Tokens) : Option (Option String × Tokens) := do
  let t ← acquire ts
  match mode with
  | .dependency => pure (none,t)
  | .moduleSelf =>
    let (key,t) ← condition (← take [.word "if",.lp] t)
    pure (some key,← increment key t)
  | .scriptSelf =>
    let (key,t) ← condition (← take [.word "var",.word "isFirstScript",.eq] t)
    let t ← take [.semi,.word "if",.lp,.word "isFirstScript"] t
    let t ← take [.word "var",.word "p",.eq] (← increment key t)
    pure (some key,t)

def asyncHandler (ts : Tokens) : Option (Text × Tokens) := do
  let (path,t) ← literal (← take [.word "Promise",.dot,.word "all",.lp,.lb] ts)
  let t ← take [.comma,.word "import",.lp,.str path,.rp,.comma,.rb,.rp,.dot,
    .word "then",.lp,.word "async"] t
  guard (sameLine t)
  let t ← arrow (← take [.lp,.rp] t)
  let awaited : List Lexeme := [.word "await",.word "import",.lp,.str path,.rp,.semi]
  return (path,← take (.lc :: awaited ++ awaited) t)

def notifications : List Lexeme :=
  [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi]

def ending (mode : Profile) (t : Tokens) : Option Tokens := do
  let t ← take [.rc,.rp] t
  match mode with
  | .scriptSelf => take ([.semi,.word "if",.lp,.word "isFirstScript",.rp,.lc,
      .word "p"] ++ notifications ++ [.rc]) t
  | _ => take notifications t

def parse (mode : Profile) (ts : Tokens) : Option Client := do
  let (previous,t) ← prelude mode ts
  let (path,t) ← asyncHandler t
  let ⟨.word key,_⟩ :: t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "global",.dot] t
    | none
  guard (safe key && previous.getD key == key)
  let ⟨.number n,_⟩ :: t ← take [.comma] t | none
  let [] ← ending mode (← message t) | none
  return ⟨path,key,n⟩

def scriptSource (strict : Bool) (k : Profile) (source : String) : Option Client := do
  parse k (← Runtime.tokenize strict source)

def moduleSource (k : Profile) (source : String) : Option Client := do
  parse k (← Modules.tokenizeModule source)

theorem scriptRead {strict k source p} (h : scriptSource strict k source = some p) :
    ∃ ts, Runtime.Lex.Scanned true true (bytes source) ts ∧ parse k ts = some p := by
  obtain ⟨ts,read,ok⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨ts,Runtime.tokenize_sound read,ok⟩

theorem moduleRead {k source p} (h : moduleSource k source = some p) :
    ∃ ts, Runtime.Lex.Scanned false true (bytes source) ts ∧ parse k ts = some p := by
  obtain ⟨ts,read,ok⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨ts,Modules.tokenized read,ok⟩

theorem both {k source p} (ok : scriptSource false k source = some p) :
    ∀ strict, scriptSource strict k source = some p := by
  intro strict
  cases strict with
  | false => exact ok
  | true => unfold scriptSource; rw [Runtime.tokenize_strict]; exact ok

end JsProof.Test262.DynamicOnce
