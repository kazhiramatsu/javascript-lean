import Test262FunctionAccessLaws

/-!
Literal source grammar for ordinary, declared and dynamically created strict functions. Parse the complete body under a no-escape restriction, and separately check the raw directive in the dynamic argument. A loop inside the callee requires an explicit call with that same function as the receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAccess
open Objects (Object Heap ObjectId Descriptor Key)
open GeneratorMeta (V num flag key str fn link hidden)
open Classes.Restricted (RestrictedKey)
open GeneratorMeta (repack unpack)

open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii)
open Values (Text)
open AnnexEval (Reader message)
open AsyncFromSync (take start finish numberToken textToken)

/-- No escapes in this profile. The outer Script's explicit directive
must not be recognized from an escape sequence or a line continuation. -/
def lex (src : String) : JsProof.Result Tokens :=
  if (bytes src).contains '\\' then reject "access" "escapes outside this grammar"
  else AsyncFromSync.lexAll src

theorem scanned {src ts} (ok : lex src = .ok ts) :
    (bytes src).contains '\\' = false ∧ Runtime.Lex.Scanned false false (bytes src) ts := by
  rw [lex] at ok
  cases slash : (bytes src).contains '\\' <;> rw [slash] at ok
  · exact ⟨rfl,AsyncFromSync.scanned ok⟩
  · cases ok

def field : Reader Field
  | ⟨.word "caller",_⟩::t => some (.caller,t)
  | ⟨.word "arguments",_⟩::t => some (.arguments,t)
  | _ => none

def propertyName (t : Tokens) : Option (Field × Tokens) := do
  let (s,t) ← textToken t
  if s = ascii "caller" then pure (.caller,t)
  else if s = ascii "arguments" then pure (.arguments,t)
  else none

def loop (obj : String) : Reader Field := fun ts => do
  let t ← take [.word "for",.lp,.word "var",.word "tempIndex",.word "in",.word obj,.rp,.lc,
    .word "assert",.dot,.word "notSameValue",.lp,.word "tempIndex",.comma] ts
  let (k,t) ← propertyName t
  pure (k,← take [.rp,.semi,.rc] (message t))

def body : Reader (Option Field) := fun ts => do
  let t ← take [.str (ascii "use strict"),.semi] ts
  match t with
  | ⟨.word "for",_⟩::_ =>
    let (k,t) ← loop "this" t
    pure (some k,t)
  | _ => pure (none,t)

def dynamic (s : Text) : Option (Option Field) := do
  guard (LexicalDynamic.exactDirective s)
  AnnexConflict.textArgument body [s]

def checkedBody (s : Text) (probe : Option Field) :=
  (s.take 13 = ascii "'use strict';" ∨ s.take 13 = ascii "\"use strict\";") ∧
    AnnexConflict.Decoded body [s] probe

theorem dynamic_sound {s probe} (ok : dynamic s = some probe) :
    checkedBody s probe := by
  obtain ⟨_,directive,ok⟩ := unpack ok
  exact ⟨LexicalDynamic.directive_iff.mp (GeneratorMeta.guarded directive),AnnexConflict.text_sound ok⟩

def thrown := take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.word "function",
  .lp,.rp,.lc]

def access (x : String) : Reader (Field × Test) := fun ts => do
  let ((k,q),t) ← match ts with
    | ⟨.word "var",_⟩::t => do
      let (k,u) ← field (← take [.word "temp",.eq,.word x,.dot] t)
      pure ((k,Test.read),u)
    | _ => do
      let (k,t) ← field (← take [.word x,.dot] ts)
      let (n,t) ← numberToken (← take [.eq] t)
      pure ((k,Test.write n),t)
  pure ((k,q),← take [.semi,.rc,.rp,.semi] t)

def use (o : Origin) (probe : Option Field) : Reader Program := fun ts => do
  match probe with
  | some k =>
    let t ← take [.word "foo",.dot,.word "call",.lp,.word "foo",.rp,.semi] ts
    pure (.exercise o k (.enumerate true),t)
  | none =>
    match ts with
    | ⟨.word "for",_⟩::_ =>
      let (k,t) ← loop "foo" ts
      pure (.exercise o k (.enumerate false),t)
    | _ =>
      let ((k,q),t) ← access "foo" (← thrown ts)
      pure (.exercise o k q,t)

def constructorBody (ts : Tokens) : Option (Program × Tokens) := do
  let (construct,t) := match ts with
    | ⟨.word "new",_⟩::t => (true,t)
    | _ => (false,ts)
  let (s,t) ← textToken (← take [.word "Function",.lp] t)
  let probe ← dynamic s
  use (.dynamic construct s) probe (← take [.rp,.semi] t)

def typedDeclaration : Reader Program := fun ts => do
  let (inside,t) ← body (← take [.word "function",.word "foo",.lp,.rp,.lc] ts)
  use .declaration inside (← take [.rc] t)

end JsProof.Test262.FunctionAccess
