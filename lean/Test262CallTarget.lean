import Test262CallTargetNew

/-!
Recognize ordinary calls and constructions. Bind both the invocation syntax and the assertion operands to the newTarget slots and the global variable update.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallTarget
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)

abbrev lex := TemplateValues.lex

inductive Expected where
  | absent | fn | custom
  deriving Repr, DecidableEq, Lean.ToExpr

def Expected.value : Expected → V
  | .absent => .undef
  | .fn => .object 7
  | .custom => .object 9

inductive Ordinary where
  | simple | via (m : Forward) | tag
  deriving Repr, Lean.ToExpr

inductive Program where
  | ordinary (how : Ordinary) (e : Expected)
  | property (e : Expected)
  | twice (first second : Expected)
  | reflect (first second : Expected)
  deriving Repr, Lean.ToExpr

def approved : Program → Bool
  | .ordinary _ e | .property e => decide (e.value = .undef)
  | .twice a b => decide (a.value = .object 7 ∧ b.value = .object 7)
  | .reflect a b => decide (a.value = .object 7 ∧ b.value = .object 9)

def Ordinary.Ran (strict : Bool) : Ordinary → Prop
  | .simple => bare strict (ready null) [] (ready .undef)
  | .via m => Forwarded strict m
  | .tag => Tagged strict

def Observed (strict : Bool) (p : Program) :=
  approved p = true ∧
  match p with
  | .ordinary how e => Declared strict ∧ how.Ran strict ∧ e.value = .undef
  | .property e => Property strict ∧ e.value = .undef
  | .twice a b => Twice strict ∧ a.value = .object 7 ∧ b.value = .object 7
  | .reflect a b => Reflects strict ∧ a.value = .object 7 ∧ b.value = .object 9

theorem evaluated (strict : Bool) (ok : approved p = true) : Observed strict p := by
  refine ⟨ok,?_⟩
  cases p with
  | ordinary how e =>
    refine ⟨basic strict,?_,of_decide_eq_true ok⟩
    cases how with
    | simple => exact direct strict
    | via m => exact forwarded strict m
    | tag => exact tagged strict
  | property e => exact ⟨property strict,of_decide_eq_true ok⟩
  | twice a b => exact ⟨twice strict,of_decide_eq_true ok⟩
  | reflect a b => exact ⟨reflects strict,of_decide_eq_true ok⟩

def saved := take [.word "newTarget",.eq,.word "new",.dot,.word "target",.semi]
def reset := take [.word "newTarget",.eq,.word "null",.semi]
def declaredTarget (ts : Tokens) := take [.word "var"] ts >>= reset

def declaredFunction (ts : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "f",.lp,.rp,.lc] ts
  take [.rc] (← saved t)

def checkBegin := take [.word "assert",.dot,.word "sameValue",.lp,.word "newTarget",.comma]
def checkEnd (ts : Tokens) : Option Tokens := do
  let t ← match ts with
    | ⟨.comma,_⟩::⟨.str _,_⟩::more => pure more
    | _ => pure ts
  take [.rp,.semi] t

def expected (canF canCustom : Bool) (ts : Tokens) : Option (Expected × Tokens) := do
  let ⟨.word name,_⟩ :: t ← checkBegin ts | none
  let answer ← match name with
    | "undefined" => pure Expected.absent
    | "f" => if canF then pure Expected.fn else none
    | "customNewTarget" => if canCustom then pure Expected.custom else none
    | _ => none
  return (answer,← checkEnd t)

def ordinaryInput (ts : Tokens) : Option (Ordinary × Tokens) :=
  ((take [.word "f",.lp,.rp,.semi] ts).map (Ordinary.simple,·)) <|>
  ((take [.word "f",.dot,.word "apply",.lp,.lc,.rc,.rp,.semi] ts).map (Ordinary.via .apply,·)) <|>
  ((take [.word "f",.dot,.word "call",.lp,.lc,.rc,.rp,.semi] ts).map (Ordinary.via .send,·)) <|>
  ((take [.word "Reflect",.dot,.word "apply",.lp,.word "f",.comma,.lc,.rc,.comma,.lb,.rb,
    .rp,.semi] ts).map (Ordinary.via .reflect,·)) <|>
  ((take [.word "f",TemplateValues.Scanner.start true,.str [],.str [],
    TemplateValues.Scanner.boundary .final,.semi] ts).map (Ordinary.tag,·))

def declaredClient (ts : Tokens) : Option Program := do
  let t ← declaredFunction (← declaredTarget ts)
  if let some (how,t) := ordinaryInput t then
    let (e,[]) ← expected true false t | none
    return .ordinary how e
  let (a,t) ← expected true false (← take [.word "new",.word "f",.semi] t)
  let (b,[]) ← expected true false (← take [.word "new",.word "f",.lp,.rp,.semi] (← reset t)) | none
  return .twice a b

def constructBegin := take [.word "Reflect",.dot,.word "construct",.lp,.word "f",.comma,.lb,.rb]

def reflectClient (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "customNewTarget",.eq,.word "function",.lp,.rp,.lc,.rc,.semi] ts
  let t ← declaredFunction (← declaredTarget t)
  let (a,t) ← expected true true (← take [.rp,.semi] (← constructBegin t))
  let t ← take [.comma,.word "customNewTarget",.rp,.semi] (← constructBegin t)
  let (b,[]) ← expected true true t | none
  return .reflect a b

def getClient (ts : Tokens) : Option Program := do
  let t ← take [.word "var",.word "obj",.eq,.lc,.word "get",.word "m",.lp,.rp,.lc] (← declaredTarget ts)
  let t ← take [.rc,.rc,.semi,.word "obj",.dot,.word "m",.semi] (← saved t)
  let (e,[]) ← expected false false t | none
  return .property e

def parse (ts : Tokens) := declaredClient ts <|> getClient ts <|> reflectClient ts

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    TemplateValues.Scanner.Scanned [] false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,TemplateValues.scanned scan,parsed,run.1⟩

end JsProof.Test262.CallTarget
