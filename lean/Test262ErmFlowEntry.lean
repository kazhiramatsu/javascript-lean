import Test262ErmAbrupt

/-!
Acquire in declaration order and reuse the same outer lexical location in every callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmFlow
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)
open ResourceEffect.Jobs (Machine waitFor unpack pack pop)
open Resources (Cursor Invocation)
open ErmState (fire returned)
open ResourceEffect (callback)
open UsingRun (Ticket Saved)
open ResourceEffect (hooks)
open ErmOrder (Method)


abbrev lex := ErmLocal.lex

/-- syncLast only occurs under mixed declarations. A fallback comes
    from a missing async symbol and a present sync symbol. -/
inductive Form where
  | function (awaited : Bool)
  | block (fallback syncLast : Bool) (body : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  form : Form
  first : Method
  second : Method
  expected : List Nat
  deriving Repr, Lean.ToExpr

def Form.hint : Form → Family
  | .block _ true _ => .sync
  | _ => .async

def Form.symbol : Form → Family
  | .block true .. => .sync
  | _ => .async

def Form.output : Form → Nat
  | .function _ => 1
  | _ => 0

def Form.order : Form → List Task
  | .function false => [.dispose 1,.observe,.dispose 1]
  | .function true => [.dispose 1,.dispose 1,.complete 0,.observe]
  | .block _ false _ => [.dispose 0,.dispose 0,.observe]
  | .block _ true _ => [.dispose 0,.observe]

def values (ns : List Nat) : List ResourceEffect.Source :=
  ns.map fun n => .constant (num n)

def Program.full (p : Program) :=
  match p.form with
  | .function _ => [p.second.pushed,p.first.pushed]
  | .block _ _ n => [n,p.second.pushed,p.first.pushed]

/-- The array is captured by binding, including a possible reassignment
    after function creation and before invocation. -/
def rebind (f : Frame) : Option Frame := do
  let (v,h) ← ResourceEffect.makeArray f.heap []
  let t ← ResourceEffect.put f.env h f.env.scope "disposed" v
  pure {f with heap := t}

theorem reassigned {f t} (ok : rebind f = some t) :
    ∃ v h, ResourceEffect.makeArray f.heap [] = some (v,h) ∧
      Objects.Set (ResourceStack.calls f.env.family) h f.env.scope (key "disposed") v
        (.object f.env.scope) 1 (.normal true,t.heap) ∧ t.env = f.env := by
  unfold rebind at ok
  cases made : ResourceEffect.makeArray f.heap [] with
  | none => rw [made] at ok; cases ok
  | some pair =>
    obtain ⟨v,h⟩ := pair
    simp only [made,Option.bind_eq_bind,Option.bind_some] at ok
    obtain ⟨u,write,last⟩ := Assign.bind_some_iff.mp ok
    cases last
    exact ⟨v,h,rfl,ResourceNewTarget.written write,rfl⟩

def renew (f : Frame) : Option Frame := do
  let previous ← ResourceEffect.ref f.env f.heap "disposed"
  let t ← rebind f
  let current ← ResourceEffect.ref t.env t.heap "disposed"
  guard (previous ≠ current)
  pure t

theorem distinct {f t} (ok : renew f = some t) :
    ∃ a b, ResourceEffect.ref f.env f.heap "disposed" = some a ∧
      rebind f = some t ∧
      ResourceEffect.ref t.env t.heap "disposed" = some b ∧ a ≠ b := by
  obtain ⟨a,old,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,alloc,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,current,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,different,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨a,b,old,alloc,current,gate.mp different⟩

def scope (form : Form) : Option Frame := do
  let f ← ErmLocal.runLocal .async ["disposed","x","y"] [.variableDef "disposed" .array]
    ErmOrder.root.2.world
  match form with
  | .block .. => pure f
  | .function awaited =>
    let u ← if awaited then renew f else some f
    let (body,s) := promise {world := u.heap}
    guard (body = 1)
    pure {u with heap := s.world}

def literal (sym : Family) (m : Method) : ResourceEffect.Literal :=
  ⟨some ("value",num m.value),[.method sym ⟨false,.push (.literal (num m.pushed)) none⟩]⟩

def acquire (f : Frame) (name : String) (k : Family) (l : ResourceEffect.Literal) :
    Option (Ticket × Frame) := do
  let (.object i,t) ← ResourceEffect.literal f l | none
  let (ticket,h) ← UsingRun.capture (hooks t.env) k i t.heap
  let u ← ResourceEffect.assign {t with heap := h} name (.object i)
  pure (ticket,u)

structure Registered (f : Frame) (name : String) (k : Family) (l : ResourceEffect.Literal)
    (x : Ticket) (u : Frame) : Prop where
  detail : ∃ i t h, ResourceEffect.literal f l = some (.object i,t) ∧
    UsingRun.Captured (hooks t.env) k i t.heap x h ∧ x.receiver = i ∧
    Resources.select (hooks t.env) k (.object i) t.heap = some (.normal (some x.entry),h) ∧
    ResourceEffect.assign {t with heap := h} name (.object i) = some u

theorem registered {f n k l x u} (ok : acquire f n k l = some (x,u)) : Registered f n k l x u := by
  obtain ⟨⟨v,t⟩,obj,tail⟩ := Assign.bind_some_iff.mp ok
  cases v <;> try cases tail; done
  obtain ⟨⟨z,h⟩,selected,tail⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨w,bound,last⟩ := Assign.bind_some_iff.mp tail
  cases last
  have read := UsingRun.captured selected
  exact ⟨_,t,h,obj,read,read.selection.1,read.selection.2,bound⟩

structure Scope where
  env : Env
  x : Ticket
  y : Ticket
  s : State

def before (form : Form) (f : Frame) : Option World :=
  match form with
  | .function _ => some f.heap
  | .block _ _ n => ResourceEffect.Log.push f.env f.heap "disposed" (num n)

def setup (p : Program) : Option Scope := do
  let f ← scope p.form
  let (x,t) ← acquire f "x" .async (literal p.form.symbol p.first)
  let (y,u) ← acquire t "y" p.form.hint (literal (if p.form.hint = .sync then .sync else p.form.symbol) p.second)
  let h ← before p.form u
  return ⟨u.env,x,y,{world := h}⟩

theorem initialized {p scopeOut} (ok : setup p = some scopeOut) :
    ∃ f t u, scope p.form = some f ∧
      Registered f "x" .async (literal p.form.symbol p.first) scopeOut.x t ∧
      Registered t "y" p.form.hint
        (literal (if p.form.hint = .sync then .sync else p.form.symbol) p.second) scopeOut.y u ∧
      before p.form u = some scopeOut.s.world ∧ u.env = scopeOut.env := by
  obtain ⟨f,start,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,t⟩,one,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨y,u⟩,two,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨h,body,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨f,t,u,start,registered one,registered two,body,rfl⟩

end JsProof.Test262.ErmFlow
