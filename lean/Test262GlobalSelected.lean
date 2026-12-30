import Test262GlobalSelectedTransfer
import Test262FunctionResolutionLast

/-!
An arbitrary non-empty sequence of same-name declarations selects the last body. A host Script is scanned after concatenating the cooked strings. Actual direct eval uses a separate permission and a strictness-sensitive destination.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalSelected
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take)
open Directive (key number textMessage)
open TopLevel (Env varProperty)
open TopLevel (find)
open GlobalLayer (V Reader piece literal caught closed same reserve pending installed initial)

inductive Program where
  | functions (nested : Bool) (earlier : List Nat) (last expected : Nat)
  | dynamic (varText fnText : Text) (x y checkX checkY : Nat)
  deriving Repr, Lean.ToExpr

def approved (dynamic : Bool) : Program → Bool
  | .functions _ _ last expected => !dynamic && decide (last = expected)
  | .dynamic u v x y m n => dynamic &&
    decide (read u = some .variable ∧ read v = some .function ∧ x = m ∧ y = n)

def definitions (earlier : List Nat) (last : Nat) :=
  earlier.map (fun n => ("f",number n)) ++ [("f",number last)]

def Selected (mode : Bool) (earlier : List Nat) (last : Nat) :=
  let decls := definitions earlier last
  FunctionResolution.Last.select "f" decls = some (number last) ∧
  ∃ h, FunctionResolution.Last.create mode "f" decls [] = some h ∧
    h.nodes.length = 6 ∧ h.extra.globals.own (key "f") = some (varProperty (.object 5)) ∧
    FunctionResolution.Last.resolve h "f" = some 5 ∧
    FunctionResolution.Last.call h "f" = some (number last)

theorem selected (mode : Bool) (earlier : List Nat) (last : Nat) : Selected mode earlier last :=
  let picked : FunctionResolution.Last.select "f" (definitions earlier last) =
      some (number last) := FunctionResolution.Last.last ..
  ⟨picked,FunctionResolution.Last.survives picked mode []⟩

def Observed (dynamic strict : Bool) (p : Program) : Prop :=
  approved dynamic p = true ∧
  match p with
  | .functions nested earlier last expected =>
    dynamic = false ∧ Selected (if nested then false else strict) earlier last ∧ last = expected
  | .dynamic u v x y m n =>
    dynamic = true ∧ Actual strict u evalEnv (first strict) ∧
    Actual strict v (first strict) (prior strict) ∧
    Transfer strict x y ∧ x = m ∧ y = n

theorem evaluated (strict : Bool) (ok : approved dynamic p = true) :
    Observed dynamic strict p := by
  refine ⟨ok,?_⟩
  cases p with
  | functions nested earlier last expected =>
    have chk := Bool.and_eq_true_iff.mp ok
    exact ⟨(Bool.not_eq_true' _).mp chk.1, selected ..,of_decide_eq_true chk.2⟩
  | dynamic u v x y m n =>
    have chk := Bool.and_eq_true_iff.mp ok
    obtain ⟨hu,hv,hx,hy⟩ := of_decide_eq_true chk.2
    exact ⟨chk.1,actual hu (routing strict).1,actual hv (routing strict).2.1,
      transfer strict x y,hx,hy⟩

abbrev lex := WhiteLex.lex

def returning : Reader Nat := fun ts => do
  let t ← Directive.continuation (← take [.word "return"] (← Directive.declaration "f" ts))
  let ⟨.number v,_,_⟩::t := t | none
  return (v,← take [.semi,.rc] t)

def many : Nat → Reader (List Nat × Nat)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    let (n,t) ← returning ts
    if let some ((earlier,last),t) := many fuel t then return ((n::earlier,last),t)
    return (([],n),t)

def invoked (ts : Tokens) : Option Nat := do
  let ⟨.number n,_,_⟩::t ← take [.word "assert",.dot,.word "sameValue",
    .lp,.word "f",.lp,.rp,.comma] ts | none
  let [] ← textMessage t | none
  return n

def duplicate (ts : Tokens) : Option Program := do
  let ((earlier,last),t) ← many ts.length ts
  return .functions false earlier last (← invoked t)

def combined (ts : Tokens) : Option Program := do
  let (a,t) ← string (← take [.word "$262",.dot,.word "evalScript",.lp] ts)
  let (b,t) ← string (← take [.plus] t)
  let (c,t) ← string (← take [.plus] t)
  let inner ← WhiteLex.fromText (a ++ b ++ c)
  let ((earlier,last),[]) ← many inner.length inner | none
  return .functions true earlier last (← invoked (← take [.rp,.semi] t))

def direct : Reader Text := fun ts => do
  let (s,t) ← string (← take [.word "eval",.lp] ts)
  return (s,← take [.rp,.semi] t)

def innerAssignment (intro name : String) : Reader Nat := fun ts => do
  Directive.assignment name (← take [.word intro] ts)

def dynamicCalls (ts : Tokens) : Option Program := do
  let (u,t) ← direct ts
  let (v,t) ← direct t
  let (x,t) ← GlobalLayer.inside (innerAssignment "let" "test262Var") t
  let (m,t) ← Directive.checkedNumber "test262Var" t
  let (y,t) ← GlobalLayer.inside (innerAssignment "const" "test262Fn") t
  let (n,[]) ← Directive.checkedNumber "test262Fn" t | none
  return .dynamic u v x y m n

def parse (ts : Tokens) := duplicate ts <|> combined ts <|> dynamicCalls ts

def Pass (dynamic strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed dynamic strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved dynamic p = true) (strict : Bool) :
    Pass dynamic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass dynamic strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    WhiteLex.Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved dynamic p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,WhiteLex.scanned scan,parsed,run.1⟩

end JsProof.Test262.GlobalSelected
