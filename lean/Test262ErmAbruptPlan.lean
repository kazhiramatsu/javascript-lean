import Test262ErmAbruptHarness

/-!
Eight source forms for synchronous throw, rejected disposer, missing method, fallback and a prior user exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmAbrupt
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

inductive Kind where
  | direct
  | fallback
  | delayed
  deriving Repr, Lean.ToExpr

inductive Program where
  | method (kind : Kind) (value : Nat) (message : Text)
  | mixed (syncThrows : Bool) (x y result : Nat) (message : Text)
  | user (early : Bool) (value result : Nat) (message : Text)
  | absent (value pushed : Nat)
  deriving Repr, Lean.ToExpr

def Program.ctor : Program → ObjectId
  | .absent .. => 20
  | _ => 34

def Program.target : Program → String
  | .absent .. => "TypeError"
  | _ => "Test262Error"

def Program.delay : Program → Delay
  | .method .delayed _ msg => .later msg
  | .method .fallback .. | .mixed true .. | .user false .. => .once
  | _ => .now

def Program.message : Program → Option Text
  | .absent .. => none
  | .method _ _ msg | .mixed _ _ _ _ msg | .user _ _ _ msg => some msg

def Program.starts (p : Program) : Option Frame := do
  let h := ErmFailure.root.world
  match p with
  | .absent .. => ErmLocal.runLocal .async ["values"] [.variableDef "values" .array] h
  | _ => pure ⟨{family := .async, scope := 2},h⟩

def method (k : Kind) (n : Nat) (msg : Text) : Decl :=
  match k with
  | .direct => ⟨.async,n,.async,.raise msg⟩
  | .fallback => ⟨.async,n,.sync,.raise msg⟩
  | .delayed => ⟨.async,n,.async,.afterZero msg⟩

def Program.locals : Program → List String
  | .mixed .. => ["x","y"]
  | _ => ["x"]

def prepared (p : Program) (h : World) : Option Block := do
  let f ← ErmLocal.frame .async p.locals h
  match p with
  | .method k n msg =>
    let (x,t) ← bind f "x" (method k n msg)
    pure ⟨t,.ok .undef,[x]⟩
  | .mixed syncThrows a b result msg =>
    let (x,t) ← bind f "x" ⟨.async,a,.async,if syncThrows then .result result else .raise msg⟩
    let (y,u) ← bind t "y" ⟨.sync,b,.sync,if syncThrows then .raise msg else .result result⟩
    pure ⟨u,.ok .undef,[y,x]⟩
  | .user true _ _ msg =>
    let (e,t) ← ErmFailure.create f.heap msg
    pure ⟨{f with heap := t},.error (.object e),[]⟩
  | .user false n result msg =>
    let (x,t) ← bind f "x" ⟨.async,n,.async,.result result⟩
    let (e,u) ← ErmFailure.create t.heap msg
    pure ⟨{t with heap := u},.error (.object e),[x]⟩
  | .absent n _ =>
    let t ← noMethod f n
    let (i,u) := ResourcePromise.makeError 12 t
    pure ⟨{f with heap := u},.error (.object i),[]⟩

theorem not_reached {n v msg h b}
    (ok : prepared (.user true n v msg) h = some b) :
    b.items = [] ∧ ∃ f e t, ErmLocal.frame .async ["x"] h = some f ∧
      ErmFailure.create f.heap msg = some (e,t) ∧ b.frame.heap = t ∧ b.prior = .error (.object e) := by
  obtain ⟨f,new,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨e,t⟩,fail,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨rfl,f,e,t,new,fail,rfl,rfl⟩

theorem no_push {n v h b} (ok : prepared (.absent n v) h = some b) :
    b.items = [] ∧ ∃ f t e u, ErmLocal.frame .async ["x"] h = some f ∧
      noMethod f n = some t ∧ ResourcePromise.makeError 12 t = (e,u) ∧
      b.frame.heap = u ∧ b.prior = .error (.object e) := by
  obtain ⟨f,new,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,fail,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨rfl,f,t,_,_,new,fail,rfl,rfl,rfl⟩

theorem in_reverse {which a b v msg h work}
    (ok : prepared (.mixed which a b v msg) h = some work) :
    ∃ f x t y u, ErmLocal.frame .async ["x","y"] h = some f ∧
      Bound f "x" ⟨.async,a,.async,if which then .result v else .raise msg⟩ x t ∧
      Bound t "y" ⟨.sync,b,.sync,if which then .raise msg else .result v⟩ y u ∧
      work = ⟨u,.ok .undef,[y,x]⟩ := by
  obtain ⟨f,new,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨x,t⟩,first,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨y,u⟩,second,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  exact ⟨f,x,t,y,u,new,bound first,bound second,rfl⟩

end JsProof.Test262.ErmAbrupt
