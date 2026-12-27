import Test262ClassFreshBuild

/-!
Super calls select the prototype of the captured home object even
when Function.prototype.call supplies an unrelated receiver. The receiver
itself remains the base for this and for writes to public properties.
Private getters, setters and methods return only primitive values in this
fragment. Reading a private method, in contrast, yields its object ID.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fresh
open Values Objects

abbrev Functions := List (ObjectId × Closure)

def loadData (h : Store) (receiver : ObjectId) (label : String) : Option Computed := do
  let key ← nameKey label
  let (.normal (.primitive d),after) ←
    Objects.get noCalls h receiver key (.object receiver) h.nodes.length | none
  return (.normal d,after)

def saveData (h : Store) (receiver : ObjectId) (label : String) (v : Datum) :
    Option Computed := do
  let key ← nameKey label
  let (.normal true,next) ←
    Objects.set noCalls h receiver key (.primitive v) (.object receiver) h.nodes.length | none
  return (.normal .undef,next)

theorem stored {h receiver label v out} (ok : saveData h receiver label v = some out) :
    ∃ key, nameKey label = some key ∧
      Objects.Set noCalls h receiver key (.primitive v) (.object receiver) h.nodes.length
        (.normal true,out.2) ∧ out.1 = .normal .undef := by
  rw [saveData] at ok
  obtain ⟨key,named,ok⟩ := splitBind ok
  obtain ⟨⟨status,next⟩,done,ok⟩ := splitBind ok
  cases status with
  | normal b =>
    cases b with
    | false => cases ok
    | true => cases ok; exact ⟨key,named,set_iff.mpr done,rfl⟩
  | _ => cases ok

def leaf (h : Store) (receiver : ObjectId) (arg : Datum) : Body → Option Computed
  | .constant d => some (.normal d,h)
  | .harness => some (throwHarness h [])
  | .argument => some (.normal arg,h)
  | .data label => loadData h receiver label
  | .save label => saveData h receiver label arg
  | _ => none

def superCall (fs : Functions) (h : Store) (fn : Closure) (receiver : ObjectId)
    (key : String) (arg : Datum) : Option Computed := do
  let home ← h.node fn.home
  let parent ← home.prototype
  let method ← publicMethod h parent key
  let f ← lookup method fs
  leaf h receiver arg f.item.body

theorem super_home {fs h fn receiver key arg result}
    (ok : superCall fs h fn receiver key arg = some result) :
    ∃ home parent method f, h.node fn.home = some home ∧ home.prototype = some parent ∧
      publicMethod h parent key = some method ∧ lookup method fs = some f ∧
      leaf h receiver arg f.item.body = some result := by
  rw [superCall] at ok
  obtain ⟨home,found,ok⟩ := splitBind ok
  obtain ⟨parent,linked,ok⟩ := splitBind ok
  obtain ⟨method,selected,ok⟩ := splitBind ok
  obtain ⟨f,closed,ok⟩ := splitBind ok
  exact ⟨home,parent,method,f,found,linked,selected,closed,ok⟩

def runBody (fs : Functions) (h : Store) (fn : Closure) (receiver : ObjectId)
    (arg : Datum) : Option Computed :=
  match fn.item.body with
  | .parent key => superCall fs h fn receiver key .undef
  | .saveParent label key => do
    let out ← superCall fs h fn receiver key arg
    out.bind fun d next => saveData next receiver label d
  | body => leaf h receiver arg body

def applyFn (fs : Functions) : Apply := fun id receiver arg h => do
  let fn ← lookup id fs
  runBody fs h fn receiver arg

theorem writes_receiver {fs h addr id fn label v out}
    (slot : findSlot h addr = some (.setter id))
    (closed : lookup id fs = some fn)
    (save : fn.item.body = .save label)
    (ok : privateWrite (applyFn fs) h addr v = some out) :
    ∃ key, nameKey label = some key ∧
      Objects.Set noCalls h addr.receiver key (.primitive v) (.object addr.receiver)
        h.nodes.length (.normal true,out.2) ∧ out.1 = .normal v := by
  rw [privateWrite,slot] at ok
  change (applyFn fs id addr.receiver v h >>= fun next =>
    some (next.map (fun _ => v))) = some out at ok
  obtain ⟨⟨status,next⟩,done,ok⟩ := splitBind ok
  rw [applyFn,closed] at done
  change runBody fs h fn addr.receiver v = _ at done
  rw [runBody,save] at done
  change saveData h addr.receiver label v = some (status,next) at done
  obtain ⟨key,named,wrote,returned⟩ := stored done
  change status = _ at returned
  cases returned
  cases ok
  exact ⟨key,named,wrote,rfl⟩

def asValue (out : Option Computed) : Option (Outcome Memory V) :=
  out.map (fun result => result.map Objects.Value.primitive)

def readPrivate (fs : Functions) (h : Store) (addr : Address) : Option (Outcome Memory V) :=
  match findSlot h addr with
  | some (.method id) => some (.normal (.object id),h)
  | _ => asValue (privateRead (applyFn fs) h addr)

def invokeBound (fs : Functions) (h : Store) (addr : Address) (receiver : ObjectId) :
    Option (Outcome Memory V) :=
  match findSlot h addr with
  | none => some (.typeError,h)
  | some (.method id) => asValue (applyFn fs id receiver .undef h)
  | _ => none

theorem method_identity {fs h addr id} (hit : findSlot h addr = some (.method id)) :
    readPrivate fs h addr = some (.normal (.object id),h) := by
  rw [readPrivate,hit]

theorem rebinds_after_check {fs h addr id receiver out}
    (hit : findSlot h addr = some (.method id))
    (ok : invokeBound fs h addr receiver = some out) :
    ∃ f raw, lookup id fs = some f ∧ runBody fs h f receiver .undef = some raw ∧
      out = raw.map Objects.Value.primitive := by
  rw [invokeBound,hit] at ok
  change asValue (applyFn fs id receiver .undef h) = some out at ok
  rw [asValue,applyFn] at ok
  cases found : lookup id fs with
  | none => rw [found] at ok; cases ok
  | some f =>
    rw [found] at ok
    change (runBody fs h f receiver .undef).map
      (fun r => r.map Objects.Value.primitive) = some out at ok
    cases ran : runBody fs h f receiver .undef with
    | none => rw [ran] at ok; cases ok
    | some result =>
      rw [ran] at ok
      cases ok
      exact ⟨f,result,rfl,ran,rfl⟩

theorem shared_method {fs h a b id}
    (first : findSlot h a = some (.method id)) (second : findSlot h b = some (.method id)) :
    readPrivate fs h a = readPrivate fs h b :=
  (method_identity first).trans (method_identity second).symm

theorem distinct_methods {fs h a b x y}
    (first : findSlot h a = some (.method x)) (second : findSlot h b = some (.method y))
    (ne : x ≠ y) : readPrivate fs h a ≠ readPrivate fs h b := by
  rw [method_identity first,method_identity second]
  intro eq
  cases eq
  exact ne rfl
end JsProof.Test262.Classes.Fresh
