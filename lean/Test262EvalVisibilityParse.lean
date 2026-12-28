import Test262EvalVisibilityBody

/-!
Bind the same tested identifier through the eval text, caller, assertion and callback. Both comma forms have to match their complete operands. Caller strictness and the callee's directive are checked separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalVisibility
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
open AnnexEval (Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)
open Objects.Compound
open EvalPreflight (Destination)
open EvalCells (Store Heap Scope inside top nested enter localId localFrame outer evalId root
  FunctionBody readValue absent context gate destination owner instantiate writeVar)

namespace Read

open EvalGlobal.Read (checked)

structure Form where
  test : Test
  call : Call
  name : String

def start := take [.word "function",.word "testcase",.lp,.rp,.lc]
def stop := take [.rc,.word "testcase",.lp,.rp,.semi]
def beginCall := take [.lp,.word "function",.lp,.rp,.lc]
def endCall := take [.rc,.lp,.rp,.rp,.semi]
def letCall : Reader Call := fun ts => do
  let (c,t) ← EvalScopes.Read.call ts
  pure (c,← take [.semi] t)

def variableInit : Reader (String × Nat)
  | ⟨.word "var",_⟩ :: ⟨.word x,_⟩ :: t => do
    let (n,t) ← numberToken (← take [.eq] t)
    pure ((x,n),← take [.semi] t)
  | _ => none

def expect (expr : List Lexeme) (msg : Bool) : Reader Nat := fun ts => do
  let (n,t) ← numberToken (← checked expr ts)
  if msg then pure (n,← take [.comma,.str (ascii "x"),.rp,.semi] t)
  else pure (n,← take [.rp,.semi] t)

def expectString (expr : List Lexeme) : Reader Text := fun ts => do
  let (s,t) ← textToken (← checked expr ts)
  pure (s,← take [.rp,.semi] t)

def compare : Reader Form := fun ts => do
  let t ← beginCall (← take [.word "var",.word "typeofInside",.semi] ts)
  let (c,t) ← letCall t
  let t ← endCall (← take [.word "typeofInside",.eq,.word "typeof",.word "fun",.semi] t)
  let (a,t) ← expectString [.word "typeofInside"] t
  let (b,t) ← expectString [.word "typeof",.word "fun"] t
  pure (⟨.compareTypes a b,c,"fun"⟩,t)

def typeName : Reader String
  | ⟨.lp,_⟩ :: ⟨.word x,_⟩ :: ⟨.rp,_⟩ :: t => some (x,t)
  | ⟨.word x,_⟩ :: t => some (x,t)
  | _ => none

def privateFn : Reader Form := fun ts => do
  let (c,t) ← letCall (← start ts)
  let (x,t) ← typeName (← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof"] t)
  let (v,t) ← textToken (← take [.comma] t)
  pure (⟨.privateFn v,c,x⟩,← stop (← take [.rp,.semi] t))

def nestedVar : Reader Form := fun ts => do
  let ((x,n),t) ← variableInit (← start ts)
  let innerName := if x = "x" then "inner" else x ++ "Func"
  let (c,t) ← letCall (← take [.word "function",.word innerName,.lp,.rp,.lc] t)
  let (v,t) ← expect [.word x] (x == "x") t
  let t ← stop (← take [.rc,.word innerName,.lp,.rp,.semi] t)
  pure (⟨.nestedVar n v (x == "x"),c,x⟩,t)

def globalVar : Reader Form := fun ts => do
  let ((x,n),t) ← variableInit ts
  let (c,t) ← letCall (← start t)
  let (v,t) ← expect [.word x] false t
  pure (⟨.globalVar n v,c,x⟩,← stop t)

def strictWrite : Reader Form := fun ts => do
  let (c,t) ← letCall ts
  let (rhs,t) ← numberToken (← take [.word "assert",.dot,.word "throws",.lp,
    .word "ReferenceError",.comma,.word "function",.lp,.rp,.lc,.word "x",.eq] t)
  pure (⟨.strictWrite rhs,c,"x"⟩,← take [.semi,.rc,.rp,.semi] t)

def distinct : Reader Form := fun ts => do
  let ((x,n),t) ← variableInit (← beginCall ts)
  guard (x = "x")
  let (c,t) ← letCall t
  let (a,t) ← expect [.word x] true t
  let (b,t) ← expect [.word x] false (← endCall t)
  pure (⟨.distinct n a b,c,x⟩,t)

def noLeak : Reader Form := fun ts => do
  let cond := [Lexeme.str (ascii "foo"),.word "in",.word "this"]
  let (v,t) ← textToken (← take ([.word "if",.lp,.bang,.lp] ++ cond ++
    [.rp,.rp,.lc,.lp,.number 1,.comma,.word "eval",.rp,.lp]) ts)
  let t ← take ([.rp,.semi,.word "if",.lp] ++ cond ++ [.rp,.lc]) t
  let t ← take [.word "new",.word "Test262Error",.lp,
    .str (ascii "Strict indirect eval leaked a top level declaration"),.rp,.semi,.rc,.rc]
    (← AsyncFromSync.start "throw" t)
  pure (⟨.noLeak,⟨false,v⟩,"foo"⟩,t)

def fits : Test → Code → Bool
  | .privateFn _,.fn _ | .compareTypes _ _,.fn _ => true
  | .strictWrite _,.binding _ | .noLeak,.binding _ | .distinct ..,.binding _
  | .globalVar ..,.binding _ | .nestedVar ..,.binding _ => true
  | _,_ => false

def script : Reader Scenario := fun ts => do
  let (form,t) ← compare ts <|> privateFn ts <|> nestedVar ts <|> globalVar ts <|>
    strictWrite ts <|> distinct ts <|> noLeak ts
  let b ← inner form.call.text
  guard (b.name = form.name)
  guard (fits form.test b.code)
  pure (⟨form.test,form.call,b⟩,t)

def admitted (m : Mode) (p : Scenario) :=
  match m,p.test with
  | .sloppy,.compareTypes .. => p.call.direct && !p.body.directive
  | .sloppy,.nestedVar _ _ msg => p.call.direct && !p.body.directive && msg
  | .strict,.nestedVar _ _ msg => p.call.direct && !p.body.directive && !msg
  | .strict,.strictWrite _ | .strict,.privateFn _ | .strict,.globalVar .. =>
    p.call.direct && !p.body.directive
  | .both,.nestedVar _ _ msg => p.call.direct && p.body.directive && !msg
  | .both,.privateFn _ => p.call.direct && p.body.directive
  | .both,.compareTypes .. | .both,.distinct .. => !p.call.direct
  | .both,.noLeak => !p.call.direct && p.body.directive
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


theorem argument {m ts p} (ok : read m ts = some p) :
    inner p.test.call.text = some p.test.body := by
  have parsed := (read_iff.mp ok).1
  obtain ⟨⟨_,_⟩,_,parsed⟩ := unpack parsed
  obtain ⟨_,inside,parsed⟩ := unpack parsed
  obtain ⟨_,_,parsed⟩ := unpack parsed
  obtain ⟨_,_,parsed⟩ := unpack parsed
  rw [← (Prod.mk.inj (Option.some.inj parsed)).1]
  exact inside

end JsProof.Test262.EvalVisibility
