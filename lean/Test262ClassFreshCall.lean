import Test262ClassFreshAccess

/-!
Select a public method before evaluating any explicit replacement
receiver or arguments. A second call uses the actual object yielded by
the first method. The call target may be an extracted private method
whose use of super still refers to the original home object.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fresh
open Values Objects

def firstPrimitive : List V → Option Datum
  | [] => some .undef
  | .primitive d :: _ => some d
  | _ => none

def primitive (w : World) (f : Closure) (id : ObjectId) (args : List V) :
    Option (Answer V) := do
  let arg ← firstPrimitive args
  let (out,h) ← runBody w.functions w.heap f id arg
  return (out.map Objects.Value.primitive,{w with heap := h})

def Closure.publicCall (f : Closure) (receiver : ObjectId) (args : List V) (w : World) :
    Option (Answer V) :=
  match f.item.body with
  | .access a => a.invoke f.ctx receiver args w
  | .nested => do
    let child ← f.ctx.child
    guard child.factory
    let (inner,next) ← innerClass w f.ctx.env f.ctx.owner receiver child
    return (.normal (.object inner.cls.ctor),next)
  | _ => primitive w f receiver args

def rebound (w : World) (source : ObjectId) : Option Atom → Option (ObjectId × World)
  | none => some (source,w)
  | some atom => do
    let (.object id,next) ← atom.eval w | Option.none
    return (id,next)

structure Dispatch where
  closure : Closure
  receiver : ObjectId
  args : List V
  state : World
  deriving Repr

def Call.select (q : Call) (w : World) : Option Dispatch := do
  let (.object id,ready) ← q.base.eval w | Option.none
  let method ← publicMethod ready.heap id q.key
  let closure ← lookup method ready.functions
  let (receiver,next) ← rebound ready id q.rebind
  let (args,after) ← evalArgs next q.args
  return ⟨closure,receiver,args,after⟩

def Selected (q : Call) (w : World) (d : Dispatch) : Prop :=
  ∃ id ready method next, q.base.eval w = some (.object id,ready) ∧
    publicMethod ready.heap id q.key = some method ∧
    lookup method ready.functions = some d.closure ∧
    rebound ready id q.rebind = some (d.receiver,next) ∧
    evalArgs next q.args = some (d.args,d.state)

theorem selected {q w d} (ok : Call.select q w = some d) : Selected q w d := by
  rw [Call.select] at ok
  obtain ⟨⟨value,ready⟩,base,ok⟩ := splitBind ok
  cases value with
  | object id =>
    obtain ⟨method,found,ok⟩ := splitBind ok
    obtain ⟨closure,closed,ok⟩ := splitBind ok
    obtain ⟨⟨receiver,next⟩,target,ok⟩ := splitBind ok
    obtain ⟨⟨args,after⟩,params,ok⟩ := splitBind ok
    cases ok
    exact ⟨id,ready,method,next,base,found,closed,target,params⟩
  | _ => cases ok

theorem Selected.direct {q w d} (ok : Selected q w d) (direct : q.rebind = none) :
    ∃ next, q.base.eval w = some (.object d.receiver,next) ∧
      evalArgs next q.args = some (d.args,d.state) := by
  obtain ⟨_,_,_,_,base,_,_,target,args⟩ := ok
  rw [direct,rebound] at target
  cases target
  exact ⟨_,base,args⟩

theorem Selected.receiver {q w d arg} (ok : Selected q w d) (explicit : q.rebind = some arg) :
    ∃ id ready next, q.base.eval w = some (.object id,ready) ∧
      arg.eval ready = some (.object d.receiver,next) ∧
      evalArgs next q.args = some (d.args,d.state) := by
  obtain ⟨_,_,_,_,base,_,_,target,args⟩ := ok
  rw [explicit,rebound] at target
  obtain ⟨⟨v,after⟩,ran,yes⟩ := splitBind target
  cases v with
  | object id => cases yes; exact ⟨_,_,_,base,ran,args⟩
  | _ => cases yes

def Post.complete (post : Post) (out : Answer V) : Option (Answer V) :=
  match out with
  | (.normal v,w) =>
    match post with
    | .none => some out
    | .read key => do
      let .object id := v | Option.none
      let fn ← lookup id w.functions
      guard (fn.item.hidden && fn.item.role == .method)
      return (.normal (← getValue w id key),w)
    | .call arg => do
      let .object id := v | Option.none
      let fn ← lookup id w.functions
      guard (fn.item.hidden && fn.item.role == .method)
      let (.object receiver,next) ← arg.eval w | Option.none
      primitive next fn receiver []
  | _ => some out

theorem failed_first (post : Post) (w : World) :
    post.complete (.typeError,w) = some (.typeError,w) := rfl

def Call.invoke (q : Call) (w : World) : Option (Answer V) := do
  let d ← q.select w
  let out ← d.closure.publicCall d.receiver d.args d.state
  q.post.complete out

def Invoked (q : Call) (w : World) (out : Answer V) : Prop :=
  ∃ d result, Selected q w d ∧
    d.closure.publicCall d.receiver d.args d.state = some result ∧
    (∀ a, d.closure.item.body = .access a →
      Executed a d.closure.ctx d.receiver d.args d.state result) ∧
    q.post.complete result = some out

theorem invoked {q w out} (ok : Call.invoke q w = some out) : Invoked q w out := by
  rw [Call.invoke] at ok
  obtain ⟨d,chosen,ok⟩ := splitBind ok
  obtain ⟨result,ran,ok⟩ := splitBind ok
  refine ⟨d,result,selected chosen,ran,?_,ok⟩
  intro a kind
  rw [Closure.publicCall,kind] at ran
  exact executed ran

def Expr.eval (f : Option Factory) (w : World) : Expr → Option (Answer V)
  | .atom a => do
    let (v,after) ← a.eval w
    return (.normal v,after)
  | .invoke q => q.invoke w
  | .member a key => do
    let (.object id,next) ← a.eval w | Option.none
    return (.normal (← getValue next id key),next)
  | .factory name => do
    let some builder := f | Option.none
    guard (builder.name == name)
    let (v,next) ← builder.invoke w
    return (.normal v,next)

theorem method_result {f w q out} (ok : Expr.eval f w (.invoke q) = some out) :
    Invoked q w out := invoked ok
end JsProof.Test262.Classes.Fresh
