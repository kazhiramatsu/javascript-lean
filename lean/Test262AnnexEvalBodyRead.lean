import Test262AnnexEvalBranchRead

/-!
Decode only fixed variable roles and literal returns. The syntax must describe every token up to the end of the eval text, including all sameValue arguments. A diagnostic string is consumed as inert literal data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEval
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken)

def slot : Reader Slot
  | ⟨.word "init",_⟩::ts => some (.init,ts)
  | ⟨.word "after",_⟩::ts => some (.after,ts)
  | ⟨.word "updated",_⟩::ts => some (.updated,ts)
  | _ => none

def target : Reader Source
  | ⟨.word "f",_⟩::ts => some (.f,ts)
  | ts => do
    let (x,t) ← slot ts
    pure (.snapshot x,t)

def argument : Reader (Source × Test)
  | ⟨.word "typeof",_⟩::ts => do
    let (x,t) ← target ts
    pure ((x,.functionType),t)
  | ts => do
    let (x,t) ← target ts
    match t with
    | ⟨.lp,_⟩::⟨.rp,_⟩::u => pure ((x,.call),u)
    | _ => pure ((x,.identity),t)

def message : Tokens → Tokens
  | ⟨.comma,_⟩::⟨.str _,_⟩::t => t
  | t => t

def assertion : Reader Probe := fun ts => do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let ((x,test),t) ← argument t
  let (v,t) ← literal (← take [.comma] t)
  pure (⟨x,test,v⟩,← take [.rp,.semi] (message t))

def command : Reader Command := fun ts =>
  match ts with
  | ⟨.word "function",_⟩::_ => do
    let (r,t) ← functionBody ts
    pure (.declare r,t)
  | ⟨.word "var",_⟩::_ => do
    let (n,t) ← numberToken (← take [.word "var",.word "f",.eq] ts)
    pure (.variableF n,← take [.semi] t)
  | ⟨.word "assert",_⟩::_ => do
    let (q,t) ← assertion ts
    pure (.assertion q,t)
  | ⟨.lc,_⟩::_ | ⟨.word "if",_⟩::_ | ⟨.word "switch",_⟩::_ => do
    let (b,t) ← branch ts
    pure (.block b,t)
  | _ => do
    let (x,t) ← slot ts
    pure (.save x,← take [.eq,.word "f",.semi] t)

def commands : Nat → Tokens → Option Code
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (c,t) ← command ts
    pure (c::(← commands fuel t))

def decode (ts : Tokens) := commands ts.length ts

inductive Complete : Tokens → Code → Prop where
  | nil : Complete [] []
  | cons : command ts = some (c,t) → Complete t cs → Complete ts (c::cs)

theorem complete {fuel ts code} (ok : commands fuel ts = some code) : Complete ts code := by
  induction fuel generalizing ts code with
  | zero =>
    cases ts with
    | nil => cases ok;exact .nil
    | cons => cases ok
  | succ n ih =>
    cases ts with
    | nil => cases ok;exact .nil
    | cons x xs =>
      rw [commands] at ok <;> try exact fun h => nomatch h
      obtain ⟨⟨c,t⟩,cmd,ok⟩ := GeneratorMeta.unpack ok
      obtain ⟨tail,cs,eq⟩ := GeneratorMeta.unpack ok
      cases eq
      exact .cons cmd (ih cs)

end JsProof.Test262.AnnexEval
