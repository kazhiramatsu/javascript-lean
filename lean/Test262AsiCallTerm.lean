import Test262AsiCallStore

/-!
Source-level calls evaluate the callee once before the arguments.
The argument, when present, runs on the resulting heap. A bare return
resumes with undefined, leaving the unreachable suffix unexecuted.
Numeric operations use the shared binary-expression model, including
valueOf and toString for ordinary objects.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

namespace Call
open GeneratorMeta (V num key)
open BinaryScript (World)
open JsProof.Objects (ObjectId)

abbrev Eval := Term → Env → Memory → Result

def deliver (eval : Eval) (env : Env) (s : Memory) : Option Term → Result
  | none => some (.undef,s)
  | some e => eval e env s

def invoke (eval : Eval) (s : Memory) (v : V) (arg : Option V) : Result := do
  let .object id := v | none
  let f ← lookup s id
  let env := bind f.formal (arg.getD .undef) f.env
  let t ← enter {s with calls := (id,arg)::s.calls} env f.store
  deliver eval env t f.result

theorem returned_undefined {eval s id arg f t}
    (found : lookup s id = some f)
    (entered : enter {s with calls := (id,arg)::s.calls}
      (bind f.formal (arg.getD .undef) f.env) f.store = some t)
    (bare : f.result = none) : invoke eval s (.object id) arg = some (.undef,t) := by
  dsimp only [invoke]
  rw [found]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [entered]
  dsimp only [Option.bind]
  rw [bare]
  rfl

theorem returned_formal {eval s id arg f name}
    (found : lookup s id = some f) (formal : f.formal = some name)
    (pureBody : f.store = none) (returns : f.result = some (.name name))
    (names : ∀ x env mem v, find x env = some v → eval (.name x) env mem = some (v,mem)) :
    invoke eval s (.object id) arg = some (arg.getD .undef,{s with calls := (id,arg)::s.calls}) := by
  dsimp only [invoke]
  rw [found]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [formal,pureBody]
  dsimp only [enter,Option.pure_def,Option.bind]
  rw [returns]
  dsimp only [deliver,bind]
  apply names
  simp only [find,↓reduceIte]

def next (eval : Eval) : Eval
  | .undef,_,s => some (.undef,s)
  | .num n,_,s => some (num n,s)
  | .text t,_,s => some (.primitive (.text t),s)
  | .name x,env,s => do return (← read s env x,s)
  | .typ x,env,s => do return (BinaryScript.typeOf s.heap (← read s env x),s)
  | .lambda self formal store answer _ _,env,s =>
    some (allocate s env self formal store answer)
  | .empty,_,s => some (literal s [])
  | .constructed,_,s => fresh s
  | .record x value,env,s => do
    let (v,t) ← eval value env s
    return literal t [(key x,v)]
  | .field base x,env,s => do
    let (v,t) ← eval base env s
    settle t (BinaryScript.getField x v t.heap)
  | .arithmetic mul left right,env,s => do
    let (a,t) ← eval left env s
    let (b,u) ← eval right env t
    settle u (BinaryScript.calculate (if mul then .mul else .add) u.heap a b)
  | .invoke head arg,env,s => do
    let (f,t) ← eval head env s
    match arg with
    | none => invoke eval t f none
    | some e =>
      let (v,u) ← eval e env t
      invoke eval u f (some v)

def eval : Nat → Eval
  | 0 => fun _ _ _ => none
  | n+1 => next (eval n)

theorem found (ok : find x env = some v) (n : Nat) (s : Memory) :
    eval (n+1) (.name x) env s = some (v,s) := by
  rw [eval,next,captured ok]; rfl

theorem no_dead_code (n s env self formal store result r dead) :
    eval (n+1) (.lambda self formal store result r dead) env s =
    eval (n+1) (.lambda self formal store result r none) env s := by rfl

theorem ordered {n left right env s mul out}
    (ok : eval (n+1) (.arithmetic mul left right) env s = some out) :
    ∃ a t b u, eval n left env s = some (a,t) ∧ eval n right env t = some (b,u) ∧
      BinaryScript.Calculated (if mul then .mul else .add) u.heap a b (.ok out.1,out.2.heap) ∧
      out.2.calls = u.calls := by
  rw [eval,next] at ok
  cases l : eval n left env s with
  | none => rw [l] at ok; cases ok
  | some p =>
    obtain ⟨a,t⟩ := p
    simp only [l,Option.bind_eq_bind,Option.bind] at ok
    cases r : eval n right env t with
    | none => rw [r] at ok; cases ok
    | some p =>
      obtain ⟨b,u⟩ := p
      simp only [r,settle] at ok
      cases c : BinaryScript.calculate (if mul then .mul else .add) u.heap a b with
      | none => rw [c] at ok; cases ok
      | some p =>
        obtain ⟨res,h⟩ := p
        cases res <;> rw [c] at ok <;> cases ok
        exact ⟨a,t,b,u,rfl,r,BinaryScript.calculate_iff.mp c,rfl⟩

end Call

end JsProof.Test262.Asi
