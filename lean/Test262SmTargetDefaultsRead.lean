import Test262AsyncSourceTextRead
import Test262GeneratorMetaSyntax
import Test262GlobalNames

/-!
Keep raw source units between function and the closing brace. The eval call must build exactly a parenthesized copy of the declared function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetDefaults
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Lexeme)
open AsyncSourceText (Token Stream Tokens take capture literal Definition stringify)
open GeneratorMeta (unpack guarded repack)

abbrev lex := AsyncSourceText.lexAll

def name : Tokens → Option (String × Tokens)
  | ⟨.word n,_,_,_⟩::ts => do guard (Realm.scriptIdentifier n);pure (n,ts)
  | _ => none

structure Signature where
  id : String
  required : String
  defaulted : String
  deriving DecidableEq, Lean.ToExpr

structure Checked where
  params : Signature
  source : Text
  deriving DecidableEq, Lean.ToExpr

def definition (ts : Tokens) : Option (Signature × Tokens) := do
  let (f,t) ← name (←take [.word "function"] ts)
  let (x,t) ← name (←take [.lp] t)
  let (y,t) ← name (←take [.comma] t)
  guard (x != y)
  let t ← take [.eq,.word "new",.dot,.word "target",.rp,.lc] t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word y,.comma,.word x,.rp,.semi,.rc] t
  pure (⟨f,x,y⟩,t)

def extract (ts : Tokens) : Option (Checked × Tokens) := do
  let (params,t) ← definition ts
  pure (⟨params,←capture ts t⟩,t)

def Captured (ts t : Tokens) (x : Checked) :=
  definition ts = some (x.params,t) ∧ capture ts t = some x.source

theorem extract_iff {ts t x} : extract ts = some (x,t) ↔ Captured ts t x := by
  constructor
  · intro ok
    obtain ⟨⟨d,u⟩,decl,ok⟩ := unpack ok
    obtain ⟨bytes,raw,ok⟩ := unpack ok
    cases ok
    exact ⟨decl,raw⟩
  · rintro ⟨defn,raw⟩
    exact repack defn (repack raw rfl)

theorem Captured.spelling {ts t x} (ok : Captured ts t x) (raw : Text) :
    (∃ first inner, ts = first :: (inner ++ t) ∧ x.source = first.raw ++ inner.flatMap Token.render) ∧
    (∃ lead, (Stream.mk ts raw).render = lead ++ x.source ++ (Stream.mk t raw).render) :=
  ⟨AsyncSourceText.captured ok.2,AsyncSourceText.source_bounds ok.2⟩

structure Uses where
  newSelf : Bool
  callSelf : Bool
  deriving Lean.ToExpr

structure Group where
  definition : Checked
  original : Uses
  aliasName : String
  copy : Uses
  deriving Lean.ToExpr

structure Program where
  root : Group
  wrapper : String
  inner : Group
  deriving Lean.ToExpr

def arg (f : String) (ts : Tokens) : Option (Bool × Tokens) := do
  if let some t := take [.word f] ts then pure (true,t)
  else pure (false,←take [.word "undefined"] ts)

def uses (f : String) (ts : Tokens) : Option (Uses × Tokens) := do
  let (x,t) ← arg f (←take [.word "new",.word f,.lp] ts)
  let (y,t) ← arg f (←take [.rp,.semi,.word f,.lp] t)
  pure (⟨x,y⟩,←take [.rp,.semi] t)

def rest (original : Checked) (ts : Tokens) : Option (Uses × String × Uses × Tokens) := do
  let id := original.params.id
  let (seen,t) ← uses id ts
  let (aliasName,t) ← name (←take [.word "let"] t)
  guard (id != aliasName)
  let t ← take [.eq,.word "eval",.lp,.str [40],.plus,.word id,.dot,.word "toString",.lp,.rp,
    .plus,.str [41],.rp,.semi] t
  let (copy,t) ← uses aliasName t
  pure (seen,aliasName,copy,t)

def group (ts : Tokens) : Option (Group × Tokens) := do
  let (x,t) ← extract ts
  let (a,n,b,t) ← rest x t
  pure (⟨x,a,n,b⟩,t)

def parse (s : Stream) : Option Program := do
  let (top,t) ← group s.tokens
  let (wrapper,t) ← name (←take [.word "function"] t)
  guard (wrapper != top.definition.params.id && wrapper != top.aliasName)
  let start ← take [.lp,.rp,.lc] t
  let _ ← capture s.tokens start
  let (inner,t) ← group start
  let [] ← take [.rc,.word wrapper,.lp,.rp,.semi,.word "new",.word wrapper,.lp,.rp,.semi] t | none
  pure ⟨top,wrapper,inner⟩

end JsProof.Test262.SmTargetDefaults
