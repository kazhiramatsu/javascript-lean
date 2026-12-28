import Test262EvalGlobalBody

/-!
Outer Script grammar. The two profiles requiring propertyHelper.js are disjoint from the duplicate-declaration scripts. Neither half can be parsed while ignoring an unmatched assertion or attribute.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalGlobal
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
open AnnexEval (State Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)

namespace Read

def setup : Reader Prior
  | ⟨.word "var",_⟩ :: t => do
    let (n,t) ← numberToken (← take [.word "x",.eq] t)
    pure (.binding n,← take [.semi] t)
  | ⟨.word "Object",_⟩ :: t => do
    let (e,t) ← booleanToken (← take [.dot,.word "defineProperty",.lp,.word "this",.comma,
      .str (ascii "f"),.comma,.lc,.word "enumerable",.colon] t)
    let (w,t) ← booleanToken (← take [.comma,.word "writable",.colon] t)
    let (c,t) ← booleanToken (← take [.comma,.word "configurable",.colon] t)
    pure (.property ⟨w,e,c⟩,← take [.rp,.semi] (← endObject t))
  | t => some (.absent,t)

def descriptor : Reader Attributes := fun ts => do
  let (w,t) ← booleanToken (← take [.word "writable",.colon] ts)
  let (e,t) ← booleanToken (← take [.comma,.word "enumerable",.colon] t)
  let (c,t) ← booleanToken (← take [.comma,.word "configurable",.colon] t)
  pure (⟨w,e,c⟩,← take [.rp,.semi] (← endObject t))

def verify (x : String) :=
  take [.word "verifyProperty",.lp,.word "this",.comma,.str (ascii x),.comma,.lc]

def checked (expression : List Lexeme) :=
  take ([.word "assert",.dot,.word "sameValue",.lp] ++ expression ++ [.comma])

def result (f msg : String) : Reader Text := fun ts => do
  let (v,t) ← textToken (← checked [.word f,.lp,.rp] ts)
  pure (v,← take [.comma,.str (ascii msg),.rp,.semi] t)

def answer : Code → Reader Claim
  | .duplicate .. => fun ts => do
    let (a,t) ← result "initial" "initial value" ts
    let (b,t) ← result "f" "value following declaration evaluation" t
    pure (.duplicate a b,t)
  | .function _ => fun ts => do
    let (attributes,t) ← descriptor (← verify "f" ts)
    let t ← take [.str (ascii "function"),.rp,.semi] (← checked [.word "typeof",.word "initial"] t)
    let (n,t) ← numberToken (← checked [.word "initial",.lp,.rp] t)
    pure (.single n attributes,← take [.rp,.semi] t)
  | .binding _ => fun ts => do
    let (n,t) ← literal (← take [.word "value",.colon] (← verify "x" ts))
    let (attributes,t) ← descriptor (← take [.comma] t)
    let (initial,t) ← literal (← checked [.word "initial"] t)
    pure (.binding n initial attributes,← take [.rp,.semi] t)

def fits : Prior → Code → Bool
  | .property _,.function _ | .binding _,.binding _ | .absent,_ => true
  | _,_ => false

def start : Reader Bool
  | ⟨.eq,_⟩ :: t => do pure (true,← take [.word "null",.semi] t)
  | t => do pure (false,← take [.semi] t)

def script : Reader Scenario := fun ts => do
  let t ← take [.word "var",.word "initial"] ts
  let (nul,t) ← start t
  let (prior,t) ← setup t
  let (c,t) ← EvalScopes.Read.call t
  let code ← inner c.text
  guard (fits prior code)
  let (claim,t) ← answer code (← take [.semi] t)
  pure (⟨nul,prior,c,code,claim⟩,t)

def admitted (helper : Bool) (mode : Mode) (p : Scenario) : Bool :=
  helper == p.code.helper && match mode with
    | .sloppy => p.call.direct
    | .both => !p.call.direct
    | .strict => false

end Read

def read (helper : Bool) (m : Mode) (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  guard (Read.admitted helper m p)
  pure ⟨m,p⟩

theorem read_iff {helper m ts p} : read helper m ts = some p ↔
    Read.script ts = some (p.test,[]) ∧ Read.admitted helper m p.test = true ∧ p.mode = m := by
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


theorem argument {helper m ts p} (ok : read helper m ts = some p) :
    inner p.test.call.text = some p.test.code := by
  have parsed := (read_iff.mp ok).1
  obtain ⟨_,_,parsed⟩ := unpack parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := unpack parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := unpack parsed
  obtain ⟨⟨c,_⟩,_,parsed⟩ := unpack parsed
  obtain ⟨code,inside,parsed⟩ := unpack parsed
  obtain ⟨_,_,parsed⟩ := unpack parsed
  obtain ⟨_,_,parsed⟩ := unpack parsed
  obtain ⟨⟨_,_⟩,_,parsed⟩ := unpack parsed
  rw [← (Prod.mk.inj (Option.some.inj parsed)).1]
  exact inside

end JsProof.Test262.EvalGlobal
