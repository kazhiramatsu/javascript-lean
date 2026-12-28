import Test262TemplateCacheRealmWorld

/-!
Parse the caller and separately reparse the string argument in the callee realm. Indirect eval never inherits the outer script's strictness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateCacheRealm
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (Code Env Arg closure allocated invoke Called invoke_iff)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

structure Program where
  body : Code
  source : Text
  deriving Lean.ToExpr

def lex := TemplateCache.lex

namespace Read

def tag : Reader Code := fun ts => do
  let t ← take [.lp,.word "function",.lp,.word "strings",.rp,.lc] ts
  let t ← take [.word "strings",.semi,.rc,.rp] (← AsyncFromSync.start "return" t)
  TemplateValues.Read.literal (fun _ => none) t

def script : Reader Program := fun ts => do
  let t ← take [.word "var",.word "other",.eq,.word "$262",.dot,.word "createRealm",
    .lp,.rp,.dot,.word "global",.semi] ts
  let t ← take [.word "var",.word "strings1",.comma,.word "strings2",.semi] t
  let (body,t) ← tag (← take [.word "strings1",.eq] t)
  let t ← take [.semi,.word "strings2",.eq,.word "other",.dot,.word "eval",.lp] t
  let (s,t) ← textToken t
  let t ← take [.rp,.semi,.word "assert",.dot,.word "notSameValue",.lp,.word "strings1",
    .comma,.word "strings2",.rp,.semi] t
  pure (⟨body,s⟩,t)

end Read

def code (s : Text) := TemplateCache.scriptText Read.tag s

def nilEnv : Env := fun _ => none

/-- An ordinary tag with one parameter returns its first actual argument
without coercion. The evaluated substitutions, if present, are irrelevant
to that binding. The source reader only admits a literal without holes. -/
def returned (r : CallResult) : V := r.actual.headD .undef

theorem returned_template (r : CallResult) : returned r = .object r.pointer := rfl

def engine : EvalResult.Engine Code State where
  parse := fun s => do pure (.body false (← code s))
  eval := fun direct strict body w => do
    guard (!direct && !strict)
    let r ← invoke (enter w) away 7 body nilEnv
    pure (.normal (returned r),r.world)

def input (s : Text) : V := .primitive (.text s)

theorem disabled (caller : Bool) (s : Text) (w : State) :
    EvalResult.perform engine false ⟨caller,false⟩ (input s) w = none := rfl

theorem evaluated (caller : Bool) {s tag w r}
    (parsed : code s = some tag)
    (run : invoke (enter w) away 7 tag nilEnv = some r) :
    TemplateCache.Parsed Read.tag s tag ∧
    EvalResult.Performs engine true ⟨caller,false⟩ (input s) w
      (.normal (.object r.pointer)) r.world :=
  ⟨TemplateCache.parsed parsed,.complete (text := s) (body := tag) (directive := false)
    (c := .normal (returned r)) rfl rfl (repack parsed rfl)
    (repack (permit rfl) (repack run rfl))⟩

end JsProof.Test262.TemplateCacheRealm
