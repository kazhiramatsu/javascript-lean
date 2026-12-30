import Test262ErmLocalRead

/-!
Registration is synchronous for both stack families. A malformed
argument must fail while preparing a valid open stack, so a bad receiver
or a previously disposed stack cannot explain the result. Methods and
intrinsics come from the stack realm. The returned heap is threaded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmLocal
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

def Attempt.member : Attempt → String
  | .adopt .. => "adopt"
  | .defer .. => "defer"
  | .use .. | .hook .. => "use"

def HookData.value : HookData → V
  | .undef => .undef
  | .null => .primitive .null
  | .number n => num n

def arguments (h : World) : Attempt → Option (Resources.Request × World)
  | .adopt n f => some (.adopt (num n) (num f),h)
  | .defer f => some (.defer (num f),h)
  | .use n => some (.use (num n),h)
  | .hook n v => do
    guard (ResourceStack.load .async h 2 "Symbol" = some (.object 19))
    guard (ResourceStack.load .async h 19 "asyncDispose" = some (.symbol 1))
    guard (ResourceStack.load .async h 2 "undefined" = some .undef)
    let resource := (ResourceStack.plain.put (key "value") (.fresh (num n))).put
      (.symbol 1) (.fresh v.value)
    let (receiver,t) := h.allocate resource
    some (.use (.object receiver),t)

def rejectOne (a : Attempt) (h : World) : Option World := do
  guard (ResourceStack.load .async h 2 "TypeError" = some (.object 20))
  let f ← runLocal .async ["stack"] [stack .async] h
  let i ← ResourceEffect.resolve f "stack" a.member
  let (r,t) ← arguments f.heap a
  guard (t.extra.stacks i = some (.async,.pending []))
  let (.typeError,u) ← Resources.prepare (ResourceStack.hooks .async) .async r t | none
  some u

theorem preparation_failure {t u : World} {i r}
    (openSlot : t.extra.stacks i = some (.async,.pending []))
    (bad : Resources.prepare (ResourceStack.hooks .async) .async r t = some (.typeError,u)) :
    Resources.register (ResourceStack.hooks .async) .async (.object i) r t =
      some (.error (.builtin .typeError),u) := by
  rw [Resources.register,Resources.openStack,Resources.own openSlot]
  change (Resources.prepare (ResourceStack.hooks .async) .async r t).bind _ = _
  rw [bad]
  rfl

structure Rejected (a : Attempt) (h u : World) : Prop where
  builtin : ResourceStack.Reads .async h 2 "TypeError" (.object 20)
  trace : ∃ start f i r t, frame .async ["stack"] h = some start ∧
    ResourceEffect.Trace [stack .async] start f ∧
    ResourceEffect.resolve f "stack" a.member = some i ∧
    arguments f.heap a = some (r,t) ∧
    t.extra.stacks i = some (.async,.pending []) ∧
    Resources.register (ResourceStack.hooks .async) .async (.object i) r t =
      some (.error (.builtin .typeError),u)

theorem rejected {a h u} (ok : rejectOne a h = some u) : Rejected a h u := by
  obtain ⟨_,ctor,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨f,body,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨i,member,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨r,t⟩,args,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,active,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨result,v⟩,selection,ok⟩ := Assign.bind_some_iff.mp ok
  cases result <;> cases ok
  obtain ⟨start,fresh,trace⟩ := local_trace body
  exact ⟨ResourceStack.load_iff.mp (ResourceStack.gate.mp ctor),start,f,i,r,t,
    fresh,trace,member,args,ResourceStack.gate.mp active,
    preparation_failure (ResourceStack.gate.mp active) selection⟩

def rejectEach : List Trial → World → Option World
  | [],h => some h
  | x::xs,h => do rejectEach xs (← rejectOne x.act h)

inductive Rejections : List Trial → World → World → Prop where
  | endList : Rejections [] h h
  | step : Rejected x.act h t → Rejections xs t u → Rejections (x::xs) h u

theorem reject_each {trials h u} (ok : rejectEach trials h = some u) :
    Rejections trials h u := by
  induction trials generalizing h with
  | nil => cases ok; exact .endList
  | cons x xs ih =>
    obtain ⟨t,err,last⟩ := Assign.bind_some_iff.mp ok
    exact .step (rejected err) (ih last)

end JsProof.Test262.ErmLocal
