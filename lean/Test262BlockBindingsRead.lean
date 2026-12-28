import Test262BlockBindingsAtoms

/-!
Consume complete nested blocks before building a scope. Siblings share declaration checks. The only closure site is a named block function immediately called after its declaration. Extra or missing arguments are allowed for the simple parameter lists.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockBindings
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open EvalLexical (Binding select)
open LexicalInit (install access)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

namespace Read

def block (contents : Reader Plan) : Reader Plan := fun ts => do
  let (p,t) ← contents (← take [.lc] ts)
  pure (← p.wrap,t)

def handler (contents : Reader Plan) : Reader Plan := fun ts => do
  let t ← take [.word "try",.lc] ts
  let (v,t) ← value (← AsyncFromSync.start "throw" t)
  let t ← take [.semi,.rc,.word "catch",.lp] t
  let (x,t) ← name t
  let (body,t) ← contents (← take [.rp,.lc] t)
  guard (body.valid [x] && body.vars.isEmpty && body.closures == 0)
  pure ({body.block with code := .handle x (.scope [] (.step (.raise v))) body.block.code},t)

def iife (contents : Reader Plan) : Reader Plan := fun ts => do
  let (xs,t) ← params (← take [.lp,.word "function",.lp] ts)
  let (p,t) ← contents (← take [.lc] t)
  guard (p.valid xs && !p.leaves && p.vars.isEmpty && p.closures == 0)
  let (vs,t) ← args (← take [.rp,.lp] t)
  pure ({code := activate xs vs [] p.block.code,probes := p.probes},← take [.semi] t)

def probes : Nat → Reader Plan
  | 0,_ => none
  | _+1,⟨.rc,_⟩ :: t => some ({},t)
  | n+1,ts => do
    let (a,t) ← assertion ts
    let (b,t) ← probes n t
    pure (a.append b,t)

def nested : Reader Plan := fun ts => do
  let t ← take [.word "function",.word "f",.lp,.rp,.lc] ts
  let (q,t) ← probes 10 t
  guard (0 < q.probes)
  let t ← take [.word "f",.lp,.rp,.semi] t
  let p : Plan := { locals := [⟨"f",false⟩], localFn := true, closures := 1, probes := q.probes, code := .seq (.step .publish) (.call q.code) }
  pure (p,t)

def item (contents : Reader Plan) (ts : Tokens) : Option (Plan × Tokens) :=
  match ts with
  | ⟨.lc,_⟩ :: _ => block contents ts
  | ⟨.lp,_⟩ :: _ => iife contents ts
  | ⟨.word "function",_⟩ :: _ => nested ts
  | ⟨.word "try",_⟩ :: _ => handler contents ts
  | ⟨.word "assert",_⟩ :: _ => assertion ts
  | ⟨.word "return",_⟩ :: _ => returning ts
  | ⟨.word "var",_⟩ :: t => declare "var" t
  | ⟨.word "let",_⟩ :: t => declare "let" t
  | ⟨.word "const",_⟩ :: t => declare "const" t
  | _ => assignment ts

def contents : Nat → Reader Plan
  | 0,_ => none
  | _+1,⟨.rc,_⟩ :: t => some ({},t)
  | n+1,ts => do
    let (a,t) ← item (contents n) ts
    let (b,t) ← contents n t
    pure (a.append b,t)

def call (f : String) : Reader (List Literal × Option Literal) := fun ts => do
  match ts with
  | ⟨.word "assert",_⟩ :: t => do
    let (vs,t) ← args (← take [.dot,.word "sameValue",.lp,.word f,.lp] t)
    let (v,t) ← value (← take [.comma] t)
    pure ((vs,some v),← take [.rp,.semi] t)
  | _ => do
    let (vs,t) ← args (← take [.word f,.lp] ts)
    pure ((vs,none),← take [.semi] t)

def function (f : String) : Reader Program := fun ts => do
  guard (f = "fn" ∨ f = "f5")
  let (xs,t) ← params (← take [.lp] ts)
  let (p,t) ← contents 24 (← take [.lc] t)
  guard (p.valid xs && !p.localFn)
  let ((vs,expected),t) ← call f t
  guard (p.leaves = expected.isSome)
  pure (⟨some f,xs,vs,p,expected⟩,t)

def script : Reader Program
  | ⟨.word "function",_⟩ :: ⟨.word f,_⟩ :: t => function f t
  | ts => do
    let (p,t) ← block (contents 24) ts <|> handler (contents 24) ts
    guard (p.vars.isEmpty && !p.leaves && p.closures == 0)
    pure (⟨none,[],[],p,none⟩,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  guard (0 < p.count)
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) ∧ 0 < p.count := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil =>
      obtain ⟨_,count,ok⟩ := unpack ok
      cases ok
      exact ⟨source,allowed count⟩
    | cons => cases ok
  · rintro ⟨source,count⟩
    exact repack source (repack (permit count) rfl)

end JsProof.Test262.BlockBindings
