import Test262OrdinaryDynamicRun

/-!
Each eval scans the UTF-16 value of its outer string literal. Enforce the directive on the actual source of that eval, and independently recover the function body argument, including its own unescaped directive. No parameter/body token can cross from one input to the other.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OrdinaryDynamic
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd rejectIf failure lit)
open GeneratorMeta (ascii unpack repack)
open AnnexConflict (textArgument Decoded)
open FunctionAccess (Mode)
open ForInGuard (ne)
open Values (Text)

def fromBody (s : Site) (t : Text) : Option Program := do
  let ⟨d,.assign .evaluator n⟩ ← LexicalDynamic.inner t | none
  pure (.build s d n)

theorem complete {s t p} (ok : fromBody s t = some p) :
    ∃ d n, p = .build s d n ∧ LexicalDynamic.Parsed t (assignment d n) ∧
      (d = true ↔ t.take 13 = ascii "'use strict';" ∨
                    t.take 13 = ascii "\"use strict\";") := by
  obtain ⟨⟨d,statement⟩,parsed,ok⟩ := unpack ok
  cases statement with
  | bare => cases ok
  | assign r n =>
    cases r with
    | arguments => cases ok
    | evaluator =>
      cases ok
      exact ⟨d,n,rfl,LexicalDynamic.parsed parsed,LexicalDynamic.directive parsed⟩

namespace Read

def build (s : Site) : Reader Text := fun ts => do
  let ts ← take [.word "var",.word s.id,.eq,.word "new",.word "Function",.lp] ts
  let ts ← if s.parameter then take [lit " ",.comma] ts else pure ts
  let (argument,ts) ← textToken ts
  let ts ← take [.rp,.semi] ts
  let ts ← if s.invoke then take [.word s.id,.lp,.rp,.semi] ts else pure ts
  pure (argument,ts)

def directive (d : Bool) := if d then [lit "use strict",Lexeme.semi] else []

def nestedBuild (s : Site) (d : Bool) : Reader Text :=
  fun ts => do build s (← take (directive d) ts)

def innerBuild (s : Site) (t : Text) : Option Program := do
  let strict := LexicalDynamic.exactDirective t
  guard (strict = (s.caller false))
  let argument ← textArgument (nestedBuild s strict) [t]
  fromBody s argument

theorem nestedComplete {s t p} (ok : innerBuild s t = some p) :
    LexicalDynamic.exactDirective t = s.caller false ∧
      ∃ arg d n, Decoded (nestedBuild s (s.caller false)) [t] arg ∧ p = .build s d n ∧
        LexicalDynamic.Parsed arg (assignment d n) ∧
        (d = true ↔ arg.take 13 = ascii "'use strict';" ∨
                      arg.take 13 = ascii "\"use strict\";") := by
  obtain ⟨_,allowed,step⟩ := unpack ok
  obtain ⟨t',inner,body⟩ := unpack step
  have h := ScopeEval.allowed allowed
  obtain ⟨d,n,shape,parsed,exactD⟩ := complete body
  refine ⟨h,t',d,n,?_,shape,parsed,exactD⟩
  rw [← h]
  exact AnnexConflict.text_sound inner

def expression (d : Bool) : Reader Unit := fun ts => do
  let ts ← take (directive d ++ dot "_13_1_41_s" "x" ++
    [.eq,.word "function",.word "arguments",.lp,.rp,.lc,.rc,.semi]) ts
  pure ((),ts)

def evalExpression (t : Text) : Option Program := do
  let d := LexicalDynamic.exactDirective t
  let _ ← textArgument (expression d) [t]
  pure (.arguments d)

def identity (aliasing : Bool) : Reader Unit := fun ts => do
  let ts ← take [.word "function",.word "__funcA",.lp,.word "__arg",.rp,.lc,.word "return"] ts
  let ts ← take [.word "__arg",.semi,.rc,.semi] (← tight ts)
  let ts ← if aliasing then take [.word "__funcA"] ts else pure ts
  pure ((),ts)

def readIdentity (t : Text) (aliasing : Bool) (want : Text) : Option Program := do
  let _ ← textArgument (identity aliasing) [t]
  pure (.unicode aliasing want)

theorem expressionComplete {t p} (ok : evalExpression t = some p) :
    p = .arguments (LexicalDynamic.exactDirective t) ∧
    Decoded (expression (LexicalDynamic.exactDirective t)) [t] () := by
  obtain ⟨⟨⟩,step,ok⟩ := unpack ok
  cases ok
  exact ⟨rfl,AnnexConflict.text_sound step⟩

theorem identityComplete {t a want p} (ok : readIdentity t a want = some p) :
    p = .unicode a want ∧ Decoded (identity a) [t] () := by
  obtain ⟨⟨⟩,step,ok⟩ := unpack ok
  cases ok
  exact ⟨rfl,AnnexConflict.text_sound step⟩

end Read

end JsProof.Test262.OrdinaryDynamic
