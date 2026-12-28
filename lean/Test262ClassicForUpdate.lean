import Test262ClassicForUpdateRead

/-!
Closed var, arithmetic and arrow-expression statements.
Both restricted line boundaries of the async arrow are checked.
Its body is empty and the evaluated value is discarded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForUpdate
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight)
open ForInGuard (ne testError)
open ForOf (smallNumber initializeVar increment)
open GeneratorMeta (ascii)

def hoist (ts : Tokens) : Option Program := do
  let ts ← take [.word "try",.lc,.word "index",.eq,.word "index",.semi,
    .rc,.word "catch",.lp,.word "e",.rp,.lc] ts
  let ts ← testError [] ts
  let ts ← take [.rc,.word "for",.lp,.word "var",.word "index",.eq,.number 0,.semi,
    .word "index",.word "<"] ts
  let (limit,ts) ← smallNumber ts
  let ts ← tight (← take [.semi,.word "index"] ts)
  let [] ← take [.increment,.rp,.lc,.semi,.rc] ts | none
  pure ⟨.hoisted,⟨⟨.start 0 false,.numeric .lt limit,.blank,.numeric .up⟩,.clear⟩,[]⟩

def arrow (ts : Tokens) : Option Program := do
  let ts ← initializeVar "counter" (.number 0) (← initializeVar "i" (.number 0) ts)
  let ts ← tight (← take [.word "for",.lp,.word "async"] ts)
  let ts ← tight (← take [.word "of"] ts)
  let ts ← take [.arrow,.lc,.rc,.semi,.word "i",.word "<"] ts
  let (limit,ts) ← smallNumber ts
  let ts ← take [.semi,.increment,.word "i",.rp,.lc,.increment,.word "counter",.semi,.rc] ts
  let (wanted,[]) ← ForOf.assertion "counter" ts | none
  pure ⟨.asyncArrow,⟨⟨.createArrow,.numeric .lt limit,.pre,.numeric .up⟩,.same wanted⟩,[]⟩

def duplicate (ts : Tokens) : Option Program := do
  let ts ← initializeVar "first" (.word "true") (← initializeVar "iterCount" (.number 0) ts)
  let ts ← take [.word "for",.lp,.word "var",.word "x",.semi,.word "first",.semi,
    .word "first",.eq,.word "false",.rp,.lc,.word "var",.word "x",.semi,
    .word "iterCount",.addEq,.number 1,.semi,.rc] ts
  let (wanted,[]) ← ForOf.assertion "iterCount" ts | none
  pure ⟨.repeatedVar,⟨⟨.declaration,.flag,.declareAndAdd,.off⟩,.same wanted⟩,[]⟩

def parse (ts : Tokens) : Option Program :=
  hoist ts <|> arrow ts <|> duplicate ts <|> numeric ts <|> doubled ts

def Ready (kind : Prelude) (strict : Bool) : Prop :=
  match kind with
  | .hoisted =>
      (ClassicForDeep.Cell.own false .undef).self strict = some (.own false .undef)
  | _ => True

theorem ready (kind : Prelude) (strict : Bool) : Ready kind strict := by
  cases kind <;> first | exact trivial | rfl

def finalChecks (p : Prelude) (s : Frame) : Bool :=
  match p with
  | .asyncArrow => decide (s.arrows = 1)
  | .repeatedVar => !s.first && decide (s.x = .undef)
  | _ => true

def check (p : Program) := (run (p.first::p.rest) {}).any (finalChecks p.start)

def Observed (p : Program) : Prop :=
  ∃ t, Series (p.first::p.rest) {} t ∧ finalChecks p.start t = true ∧
    Exact t.i ∧ Exact t.j ∧ ∀ e ∈ t.events, Sound e

theorem check_iff {p} : check p = true ↔ Observed p := by
  constructor
  · intro ok
    rw [check] at ok
    cases h : run (p.first::p.rest) {} with
    | none => rw [h] at ok;cases ok
    | some t =>
      rw [h] at ok
      have steps := run_iff.mp h
      exact ⟨t,steps,ok,steps.exact⟩
  · rintro ⟨t,steps,ok,_⟩
    rw [check,run_iff.mpr steps]
    exact ok

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧
    Ready p.start strict ∧ Observed p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,ready _ _,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,lexed,parsed,_,result⟩ := ok
  exact ⟨ts,p,lexed,parsed,check_iff.mpr result⟩

end JsProof.Test262.ClassicForUpdate
