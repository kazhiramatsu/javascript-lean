import Test262AnnexPropertyPublish

/-!
Two nested, fully consumed sources. Require the exact receiver, descriptor fields, undo option, generated alias and both comparison arguments. A block with an explicit return undefined and the empty function body are observationally equivalent for these property checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexProperty
open AnnexEval (V State Form Literal)
open AnnexOverwrite (Flags realm globalId)
open GeneratorMeta (key str repack unpack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open Values (Text)
open AnnexEval (Route Reader globalCall)
open AnnexOverwrite (opening attributes globalObject)
open AsyncFromSync (take)
open GeneratorMeta (ascii)

def prior : Reader Initial := fun ts => do
  match ts with
  | ⟨.word "Object",_⟩::_ =>
    let t ← take [.str (ascii "x"),.comma] (← opening ts)
    let (flags,t) ← attributes t
    let k ← match flags with
      | ⟨true,false⟩ => some Initial.fixed
      | ⟨false,true⟩ => some Initial.hidden
      | _ => none
    pure (k,← take [.rp,.semi] t)
  | _ => pure (.fresh,ts)

def verify (flags : Flags) (undo : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "verifyProperty",.lp,.word "global",.comma,.str (ascii "f"),.comma,.lc] ts
  let (got,t) ← attributes t
  guard (got = flags)
  let t ← if undo then take [.comma,.lc,.word "restore",.colon,.word "true",.rc] t else some t
  take [.rp,.semi] t

structure Request where
  initial : Initial
  route : Route
  chunks : List Text
  last : Option Literal
  deriving Lean.ToExpr

def source (ts : Tokens) : Option Request := do
  let (k,t) ← prior ts
  let ((route,chunks),t) ← globalCall t
  let (last,t) ← if k.prior then do
      let (typ,t) ← AnnexBinding.claim [.word "typeof",.word "f"] t
      pure (some typ,← verify k.flags false t)
    else pure (none,t)
  let [] := t | none
  pure ⟨k,route,chunks,last⟩

structure Body where
  expected : Literal
  form : Form
  deriving Lean.ToExpr

def inside (k : Initial) : Reader Body := fun ts => do
  let t ← take ([.word "var",.word "global",.eq] ++ globalObject ++ [.semi]) ts
  let (expected,t) ← AnnexBinding.claim [.word "f"] t
  let (form,t) ← AnnexBinding.voidBranch (← verify k.flags k.prior t)
  pure (⟨expected,form⟩,t)

structure Program where
  input : Request
  body : Body
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let p ← source ts
  let body ← AnnexConflict.textArgument (inside p.initial) p.chunks
  pure ⟨p,body⟩

def Linked (ts : Tokens) (p : Program) :=
  source ts = some p.input ∧
    AnnexConflict.Decoded (inside p.input.initial) p.input.chunks p.body

theorem linked {ts p} (ok : parse ts = some p) : Linked ts p := by
  obtain ⟨_,raw,ok⟩ := unpack ok
  obtain ⟨_,body,eq⟩ := unpack ok
  cases eq
  exact ⟨raw,AnnexConflict.text_sound body⟩

end JsProof.Test262.AnnexProperty
