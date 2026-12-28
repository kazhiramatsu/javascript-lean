import Test262IteratorAccessGetter

/-!
The callback, receiver accessor and captured method have distinct
identities. A seeded reducer mutates its original array in place.
One argument enters push while the callback receives three, including
its actual index.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)
open IteratorTrace (bump localValue setLocal dispatch createHelper)
open IteratorStream (completed complete_ok)

structure Function where
  id : ObjectId
  counter : Option String
  body : Body

structure Context where
  target : Receiver
  callback : Option Function

structure Input where
  ctx : Context
  heap : Memory
  arg : V
  seed : Option V

def argument (r : Receiver) (h : Memory) : Argument → Input
  | .none => ⟨⟨r,none⟩,h,.undef,none⟩
  | .limit n => ⟨⟨r,none⟩,h,.primitive (.number n),none⟩
  | .callback x f =>
    let (id,t) := h.allocate {}
    let ctx : Context := {target := r,callback := some (Function.mk id x f)}
    match f with
    | .push =>
      let (seed,t) := t.allocate IteratorStream.fresh
      ⟨ctx,t,.object id,some (.object seed)⟩
    | _ => ⟨ctx,t,.object id,none⟩

def apply (h : Memory) (fn : Function) (args : List V) : Option Response := do
  let t ← bump h fn.counter
  match fn.body,args with
  | .push,[.object i,v,.primitive (.number _)] => do
    let z ← Iteration.Append.push t i [v]
    return (.normal (.object i),z)
  | .identity,[v,_,.primitive (.number _)]
  | .identity,[v,.primitive (.number _)] => return (.normal v,t)
  | .constant d,_ => return (.normal (.primitive d),t)
  | .emptyArray,_ => return IteratorTrace.array t []
  | .singleton,[v,.primitive (.number _)] => return IteratorTrace.array t [some v]
  | .equal n,[.primitive (.number a),.primitive (.number _)] =>
    return (.normal (.primitive (.flag (a.strictEqual n))),t)
  | _,_ => none

theorem accumulator {h} {fn : Function} {i v k out} (push : fn.body = Body.push)
    (ok : apply h fn [.object i,v,.primitive (.number k)] = some out) :
    ∃ t z, bump h fn.counter = some t ∧ Iteration.Append.push t i [v] = some z ∧
      out = (.normal (.object i),z) := by
  unfold apply at ok
  rw [push] at ok
  obtain ⟨t,inc,rest⟩ := unpack ok
  obtain ⟨z,ran,eq⟩ := unpack rest
  cases eq
  exact ⟨t,z,inc,ran,rfl⟩

def ordinary : IteratorStream.Env := {strict := true}

def protocol (ctx : Context) (fn : ObjectId) (receiver : V) (args : List V) (h : Memory) :
    Option Response := do
  if let some user := ctx.callback then
    if user.id = fn then
      guard (decide (receiver = .undef))
      return ← apply h user args
  if fn = IteratorTrace.valuesFn || fn = IteratorStream.arrayNext then
    return IteratorStream.call ordinary fn receiver args h
  guard (decide (receiver = .object ctx.target.owner ∧ args = []))
  if fn = ctx.target.accessor then acquire h ctx.target.getter
  else advance h fn ctx.target.getter

def call (ctx : Context) : Calls Cell :=
  fun fn self args h => completed h (protocol ctx fn self args h)

def callable (ctx : Context) (h : Memory) (fn : ObjectId) :=
  ctx.callback.any (fun f => f.id == fn) || fn == ctx.target.accessor ||
    ((data h).methods.lookup fn).isSome || IteratorStream.callable ordinary h fn

def hooks (ctx : Context) : Hooks Cell := ⟨call ctx,callable ctx⟩

def context (ctx : Context) : Iteration.Guard.Context Cell :=
  ⟨hooks ctx,Symbols.Constant.toPrimitive.id,fun _ => none,fun h => (.undef,(stuck h).2)⟩

def consume (ctx : Context) : Hooks Cell :=
  ⟨(fun fn self args h => match self,args with
      | .object id,[] =>
        if fn = IteratorTrace.nextFn then
          completed h (dispatch (hooks ctx) h id .next)
        else stuck h
      | _,_ => stuck h),
    fun _ fn => fn == IteratorTrace.nextFn⟩

theorem direct_step {ctx id h}
    (ok : (data ((consume ctx).call IteratorTrace.nextFn (.object id) [] h).2).invalid = false) :
    IteratorTrace.Dispatched (hooks ctx) h id .next
      ((consume ctx).call IteratorTrace.nextFn (.object id) [] h) :=
  IteratorTrace.dispatch_iff.mp
    (complete_ok (h := h) (opt := dispatch (hooks ctx) h id .next) ok)

theorem acquired_once {ctx : Context} {h prev recd z}
    (getter : Get (call ctx) h ctx.target.owner nextKey (.object ctx.target.owner) h.nodes.length
      (.normal prev,z))
    (formed : recd = (⟨ctx.target.owner,prev⟩ : Record)) :
    Iteration.direct (hooks ctx) h ctx.target.owner = some (.normal recd,z) := by
  rw [formed]
  exact Iteration.capture_once getter
end JsProof.Test262.IteratorAccess
