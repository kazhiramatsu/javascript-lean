import Test262LiteralWithEnvironment

/-!
Only sloppy Scripts, a fresh var binding, a single with and an exact throw class are accepted. A newline after throw invalidates the reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralWith
open ProxyWith (World)
open LiteralMethod.Read (take whole close)
open GeneratorMeta (unpack repack)

def lex := LiteralMethod.lex

def raises (t : Runtime.Tokens) : Option Runtime.Tokens := do
  let ⟨.word "new",false⟩::t ← take [.word "throw"] t | none
  take [.word "Test262Error",.lp,.rp,.semi,.rc,.rc] t

def head (t : Runtime.Tokens) : Option (Program × Runtime.Tokens) := do
  match ← take [.word "var"] t with
  | ⟨.word "p",_⟩::t =>
    let t ← take [.eq,.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc,.word "has",.colon,
      .word "function",.lp,.rp,.lc] t
    pure (.proxy,← take [.rp,.semi] (← raises t))
  | ⟨.word "obj",_⟩::t =>
    let t ← take [.eq,.lc,.word "attr",.colon,.word "null",.comma,.word "get",.lb,
      .word "Symbol",.dot,.word "unscopables",.rb,.lp,.rp,.lc] t
    pure (.mask,← take [.semi] (← raises t))
  | _ => none

def parse (t : Runtime.Tokens) : Option Program := do
  let (p,t) ← head t
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",.comma,
    .word "function",.lp,.rp,.lc,.word "with",.lp,.word p.receiver,.rp,.lc] t
  let t ← take [.lp,.lc,.word "attr",.rc,.rp,.semi,.rc,.rc] t
  whole p (← close t)

def check (p : Program) := (run p).isSome

theorem check_iff {p} : check p = true ↔ ∃ t, Effect p t := by
  constructor
  · intro yes
    cases ok : run p with
    | none => rw [check,ok] at yes; cases yes
    | some t => exact ⟨t,run_iff.mp ok⟩
  · rintro ⟨t,ok⟩
    rw [check,run_iff.mpr ok]; rfl

def Pass (strict : Bool) (src : String) :=
  strict = false ∧ ∃ ts p t, LexedWith lex strict src ts ∧ parse ts = some p ∧ Effect p t

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) := by
  obtain ⟨t,step⟩ := check_iff.mp ok
  exact ⟨rfl,ts,p,t,lexedWith lex bind comment tokens false,parsed,step⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨m,ts,p,t,tokens,parsed,step⟩ := ok
  exact ⟨m,ts,p,tokens,parsed,check_iff.mpr ⟨t,step⟩⟩

theorem sloppy_only (src : String) : ¬Pass true src := fun h => nomatch h.1

end JsProof.Test262.LiteralWith
