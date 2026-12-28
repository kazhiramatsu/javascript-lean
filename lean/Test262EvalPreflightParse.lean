import Test262EvalPreflightSource

/-!
Exact structural wrappers. The type of error, the full catch or empty handler, the helper, the descriptor keys and all guards or messages are consumed. The fresh-realm non-extensibility condition is required at execution, so a skipped block never passes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalPreflight
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)

def lex := AsyncFromSync.lexAll

namespace Read

def invoke : Reader Call := fun ts => do
  let (c,t) ← EvalScopes.Read.call ts
  pure (c,← take [.semi] t)

def descriptor (x : String) (note : Option String) (ts : Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "getOwnPropertyDescriptor",.lp,.word "this",.comma,.str (ascii x),.rp,.comma,
    .word "undefined"] ts
  let t ← match note with
    | none => pure t
    | some msg => take [.comma,.str (ascii msg)] t
  take [.rp,.semi] t

def untouched : Reader (Shell × Call) := fun ts => do
  let (c,t) ← invoke (← take [.word "try",.lc] ts)
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.rc] t
  let t ← if c.direct then descriptor "shouldNotBeDefined" none t else do
    let t ← descriptor "shouldNotBeDefined1" (some "declaration preceding") t
    descriptor "shouldNotBeDefined2" (some "declaration following") t
  let b ← readBody c.text
  let d :: _ := b.declarations | none
  guard (d.kind = .binding ∨ d.kind = .ordinary)
  pure ((.untouched d.kind,c),t)

def catchType (sealed : Bool) : Reader (Shell × Call) := fun ts => do
  let t ← take [.word "var",.word "error",.semi,.word "try",.lc] ts
  let (c,t) ← invoke t
  guard c.direct
  let t ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc,
    .word "error",.eq,.word "e",.semi,.rc,.word "assert",.lp,.word "error",
    .word "instanceof",.word "TypeError",.rp,.semi] t
  pure ((.catchType sealed,c),t)

def assertStart (name : String) := take [.word "assert",.dot,.word "throws",.lp,
  .word name,.comma,.word "function",.lp,.rp,.lc]

def helperType (sealed : Bool) : Reader (Shell × Call) := fun ts => do
  let (c,t) ← invoke (← assertStart "TypeError" ts)
  guard (!c.direct)
  pure ((.helperType sealed,c),← take [.rc,.rp,.semi] t)

def prevent : Reader (Shell × Call) := fun ts => do
  let t ← take [.word "var",.word "nonExtensible",.semi,.word "try",.lc,
    .word "Object",.dot,.word "preventExtensions",.lp,.word "this",.rp,.semi,
    .word "nonExtensible",.eq,.bang,.word "Object",.dot,.word "isExtensible",.lp,
    .word "this",.rp,.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,
    .word "nonExtensible",.eq,.word "false",.semi,.rc,.word "if",.lp,
    .word "nonExtensible",.rp,.lc] ts
  let (p,t) ← catchType true t <|> helperType true t
  pure (p,← take [.rc] t)

def localX : Reader Call := fun ts => do
  let (c,t) ← invoke (← take [.lc,.word "let",.word "x",.semi,.lc] ts)
  pure (c,← take [.rc,.rc] t)

def localThrow : Reader (Shell × Call) := fun ts => do
  let (c,t) ← localX (← assertStart "SyntaxError" ts)
  guard c.direct
  pure ((.localThrow,c),← take [.rc,.rp,.semi] t)

def block : Reader (Shell × Call) := fun ts => do
  let (c,t) ← localX ts
  pure ((.letX true,c),t)

def outer : Reader (Shell × Call) := fun ts => do
  let t ← take [.word "let",.word "x",.semi] ts
  match t with
  | ⟨.word "var",_⟩ :: t => do
    let (c,t) ← invoke (← take [.word "caught",.semi,.word "try",.lc] t)
    guard (!c.direct)
    let t ← take [.rc,.word "catch",.lp,.word "err",.rp,.lc,.word "caught",.eq,
      .word "err",.semi,.rc,.word "assert",.dot,.word "notSameValue",.lp,.word "caught",
      .comma,.word "undefined",.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
      .word "caught",.dot,.word "constructor",.comma,.word "SyntaxError",.rp,.semi] t
    pure ((.globalCatch,c),t)
  | _ => do
    let (c,t) ← invoke t
    pure ((.letX false,c),t)

def script : Reader Scenario := fun ts => do
  let ((shell,c),tail) ← untouched ts <|> catchType false ts <|> helperType false ts <|>
    prevent ts <|> localThrow ts <|> block ts <|> outer ts
  let b ← readBody c.text
  guard (shell.typed c b)
  pure (⟨shell,c,b⟩,tail)

def admitted (mode : Mode) (p : Scenario) : Bool :=
  match p.shell,mode with
  | .untouched _,.sloppy => p.call.direct
  | .untouched _,.both => !p.call.direct
  | .catchType _,.sloppy | .localThrow,.sloppy => true
  | .helperType _,.both | .globalCatch,.both => true
  | .letX _,.strict => p.call.direct && !p.body.directive
  | .letX _,.both => !p.call.direct || p.body.directive
  | _,_ => false

end Read

def read (m : Mode) (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  guard (Read.admitted m p)
  pure ⟨m,p⟩

theorem read_iff {m ts p} : read m ts = some p ↔
    Read.script ts = some (p.test,[]) ∧ Read.admitted m p.test = true ∧ p.mode = m := by
  constructor
  · intro ok
    obtain ⟨⟨t,tail⟩,parsed,ok⟩ := unpack ok
    cases tail with
    | nil =>
      obtain ⟨_,allowed,ok⟩ := unpack ok
      cases ok
      exact ⟨parsed,ScopeEval.allowed allowed,rfl⟩
    | cons => cases ok
  · rintro ⟨parsed,allowed,rfl⟩
    exact repack parsed (repack (show _ = some () by simp [guard,allowed]) rfl)


theorem validated {m ts p} (ok : read m ts = some p) :
    Recovered p.test.call.text p.test.body ∧ p.test.shell.typed p.test.call p.test.body = true ∧
      Read.admitted m p.test = true := by
  obtain ⟨parsed,approved,_⟩ := read_iff.mp ok
  obtain ⟨⟨⟨s,c⟩,tail⟩,_,parsed⟩ := unpack parsed
  obtain ⟨b,body,parsed⟩ := unpack parsed
  obtain ⟨_,typed,parsed⟩ := unpack parsed
  have projection : (⟨s,c,b⟩ : Scenario) = p.test := (Prod.mk.inj (Option.some.inj parsed)).1
  rw [← projection] at approved ⊢
  exact ⟨recovered body,ScopeEval.allowed typed,approved⟩

end JsProof.Test262.EvalPreflight
