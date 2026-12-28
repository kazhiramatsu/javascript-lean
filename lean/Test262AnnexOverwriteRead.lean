import Test262AnnexOverwriteEffect

/-!
Full Script and eval argument with a non-configurable, enumerable, writable old function. Both call sites are global. A replacement with the same return string is still required to be a distinct fresh function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexOverwrite
open JsProof.Test262.Runtime (Tokens Lexeme)
open Values (Text)
open AnnexEval (Literal Form Route Reader branch globalCall)
open AsyncFromSync (take textToken start booleanToken)
open GeneratorMeta (ascii key str unpack)
open AnnexConflict (textArgument)

def globalObject : List Lexeme := [.word "fnGlobalObject",.lp,.rp]

def opening := take ([.word "Object",.dot,.word "defineProperty",.lp] ++ globalObject ++
  [.comma,.str (ascii "f"),.comma,.lc,.word "value",.colon])

def attributes : Reader Flags := fun ts => do
  let (e,t) ← booleanToken (← take [.word "enumerable",.colon] ts)
  let t ← take [.comma,.word "writable",.colon,.word "true",.comma,.word "configurable",.colon] t
  let (c,t) ← booleanToken t
  pure (⟨e,c⟩,← take [.rc] t)

def prior : Reader Text := fun ts => do
  let t ← take [.word "function",.lp,.rp,.lc] (← opening ts)
  let (s,t) ← textToken (← start "return" t)
  let (⟨true,false⟩,t) ← attributes (← take [.semi,.rc,.comma] t) | none
  pure (s,← take [.rp,.semi] t)

def change : Reader (Form × Text) := fun ts => do
  let (⟨form,.text s⟩,t) ← branch ts | none
  pure ((form,s),t)

structure Source where
  old : Text
  route : Route
  chunks : List Text
  kind : Literal
  expected : Literal
  deriving Lean.ToExpr

def source (ts : Tokens) : Option Source := do
  let (old,t) ← prior ts
  let ((route,chunks),t) ← globalCall t
  let (a,t) ← AnnexBinding.claim [.word "typeof",.word "f"] t
  let (b,[]) ← AnnexBinding.claim [.word "f",.lp,.rp] t | none
  pure ⟨old,route,chunks,a,b⟩

structure Program where
  input : Source
  form : Form
  replacement : Text
  deriving Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let p ← source ts
  let (form,result) ← textArgument change p.chunks
  pure ⟨p,form,result⟩

def Linked (ts : Tokens) (p : Program) :=
  source ts = some p.input ∧
    AnnexConflict.Decoded change p.input.chunks (p.form,p.replacement)

theorem linked {ts p} (ok : parse ts = some p) : Linked ts p := by
  obtain ⟨_,head,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,read,eq⟩ := unpack ok
  cases eq
  exact ⟨head,AnnexConflict.text_sound read⟩

def check (p : Program) :=
  decide (p.input.kind.value = str "function" ∧
    p.input.expected.value = .primitive (.text p.replacement))

structure Observed (p : Program) : Prop where
  before : define (anonymous p.input.old) writable original = some (first p.input.old)
  preserved : (prepared p.form p.input.old).globals.own (key "f") =
    some (writable.data original)
  published : (installed p.form p.input.old p.replacement).globals.own (key "f") =
    some (writable.data replacement)
  distinct : original ≠ replacement
  observed : run p.form p.input.old p.replacement =
    some (installed p.form p.input.old p.replacement,p.input.kind.value,p.input.expected.value)

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨(before ..).1,(intact ..).2,(retained ..).1,(before p.input.old).2.2,?_⟩
    rw [a,b]
    exact values ..
  · intro ok
    have eq := (Prod.mk.inj (Option.some.inj (ok.observed.symm.trans (values ..)))).2
    exact Prod.mk.inj eq

end JsProof.Test262.AnnexOverwrite
