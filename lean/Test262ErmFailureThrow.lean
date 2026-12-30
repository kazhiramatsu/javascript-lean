import Test262ErmFailureRealm

/-!
Throw propagation and nested suppression from the operational cursor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmFailure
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

def reason (p : Program) (env : Env) (h : World) : Option String → Option (ObjectId × World)
  | none =>
    match p with
    | .single _ msg => create h msg
    | _ => none
  | some name => do
    let i ← ResourceEffect.ref env h name
    return (i,h)

def invoke (p : Program) (env : Env) (h : World) (a : Invocation) :
    Option (ObjectId × World) := do
  let .object _ := a.thisArg | none
  let [] := a.args | none
  let ⟨false,.fail name⟩ ← callback env h a.fn | none
  reason p env h name

theorem invoked {p env h a e t} (ok : invoke p env h a = some (e,t)) :
    ∃ i name, a.thisArg = .object i ∧ a.args = [] ∧
    callback env h a.fn = some ⟨false,.fail name⟩ ∧ reason p env h name = some (e,t) ∧
    Resources.reply false (.error (.object e)) = .resumeNow (.object e) := by
  cases recv : a.thisArg <;> rw [invoke,recv] at ok <;> try cases ok; done
  cases args : a.args <;> rw [args] at ok <;> try cases ok; done
  obtain ⟨⟨async,body⟩,entry,rest⟩ := Assign.bind_some_iff.mp ok
  cases async <;> try cases rest; done
  cases body <;> try cases rest; done
  exact ⟨_,_,rfl,rfl,entry,rest,rfl⟩

/-- Only abrupt synchronous invocations of true async-dispose methods
    are admitted. They do not suspend, so all calls and suppression
    happen before the caller awaits the returned rejected promise. -/
def drain (p : Program) (env : Env) : Nat → Cursor → World → Option (ObjectId × World)
  | 0,_,_ => none
  | n+1,c,h => do
    match Resources.next c with
    | .done (.error (.object e)) => pure (e,h)
    | .call a false rest =>
      let (e,t) ← invoke p env h a
      let (next,u) := Resources.continueWith 39 rest (.error (.object e)) false t
      drain p env n next u
    | _ => none

inductive Disposed (p : Program) (env : Env) : Cursor → World → ObjectId → World → Prop where
  | done : Resources.next c = .done (.error (.object e)) → Disposed p env c h e h
  | call : Resources.next c = .call a false rest → invoke p env h a = some (i,t) →
    Resources.continueWith 39 rest (.error (.object i)) false t = (next,u) →
    Disposed p env next u e v → Disposed p env c h e v

theorem drained {p env n c h e t} (ok : drain p env n c h = some (e,t)) :
    Disposed p env c h e t := by
  induction n generalizing c h with
  | zero => cases ok
  | succ n ih =>
    cases head : Resources.next c with
    | wait => rw [drain,head] at ok; cases ok
    | done result =>
      rw [drain,head] at ok
      cases result with
      | ok _ => cases ok
      | error v => cases v <;> cases ok; exact .done head
    | call a wrapped rest =>
      rw [drain,head] at ok
      cases wrapped <;> try cases ok; done
      obtain ⟨⟨i,u⟩,call,tail⟩ := Assign.bind_some_iff.mp ok
      exact .call head call (Prod.ext rfl rfl) (ih tail)

theorem one_error {p env x fn h i t}
    (err : invoke p env h ⟨fn,.object x,[]⟩ = some (i,t)) :
    Disposed p env {todo := [.use fn x]} h i t := by
  exact .call (a:=⟨fn,.object x,[]⟩) (rest:={todo:=[]}) rfl err
    (next:={todo := [],saved := .error (.object i)}) (u:=t) rfl (.done rfl)

theorem two_errors {p env x y fx fy h a b t u}
    (first : invoke p env h ⟨fy,.object y,[]⟩ = some (b,t))
    (last : invoke p env t ⟨fx,.object x,[]⟩ = some (a,u)) :
    let (i,v) := Resources.suppress 39 (.object a) (.object b) u
    Disposed p env {todo := [.use fy y,.use fx x]} h i v ∧
    u.node i = none ∧ v.node i = some (Resources.wrapper 39 (.object a) (.object b)) ∧
    v.extra.errorData i = true := by
  have facts := Resources.suppressed 39 (.object a) (.object b) u
  refine ⟨?_,facts.1,facts.2.1,facts.2.2.1⟩
  let previous : Resources.Pending V := .error (.object b)
  let i := (Resources.suppress 39 (.object a) (.object b) u).1
  let v := (Resources.suppress 39 (.object a) (.object b) u).2
  refine .call (a:=⟨fy,.object y,[]⟩) (rest:={todo:=[.use fx x]}) rfl first
      (next:={todo := [.use fx x],saved := previous}) (u:=t) rfl ?_
  exact .call (a:=⟨fx,.object x,[]⟩) (rest:={todo:=[],saved:=previous}) rfl last
    (next:={todo := [],saved := .error (.object i)}) (u:=v) rfl (.done rfl)

end JsProof.Test262.ErmFailure
