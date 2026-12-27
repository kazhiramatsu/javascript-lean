import Test262StringMatchFallback

/-! Two user methods can observe fallback creation. The first counts
calls and returns the same fresh object each time. The second captures
its sole argument while a separate receiver method counts coercions. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringMatchCreation
open Objects
open StringFlags (getter prototype matchingKey initial)
open StringScripts (World State proto)
open Values (Text)

inductive Mode where
  | returning
  | capturing (prior : StringFlags.Literal) (converted : Text)
  deriving Repr, Lean.ToExpr

inductive Handler where
  | returns (id : ObjectId)
  | saves (receiver : Objects.Value) (value : Text)

def converter (s : Text) : StringScripts.Argument :=
  .object [(StringScripts.primitiveKey,
    .method ⟨some "count",.give (.atom (.datum (.text s)))⟩)]

def bindCounter (h : World) :=
  {h with extra.locals := ⟨"count",.primitive (.number .posZero),true⟩ :: h.extra.locals}

def setup : Mode → Option (Handler × StringFlags.Realm)
  | .returning =>
    let (i,h) := initial.heap.allocate (proto 0)
    some (.returns i,{initial with heap := h})
  | .capturing rx s => do
    if rx.valid then
      let (_,r) := StringFlags.create initial rx.codes
      let h := bindCounter (r.heap.allocate (proto 0)).2
      let (v,t) ← StringScripts.evaluate (converter s) h
      return (.saves v s,{r with heap := t})
    else none

inductive Prepared : Mode → Handler → StringFlags.Realm → Prop
  | returning : initial.heap.allocate (proto 0) = (i,h) →
      initial.heap.node i = none → h.node i = some (proto 0) →
      Prepared .returning (.returns i) {initial with heap := h}
  | capturing {rx : StringFlags.Literal} : rx.valid = true →
      StringFlags.Allocated initial rx i r →
      StringScripts.evaluate (converter s) (bindCounter (r.heap.allocate (proto 0)).2) =
        some (v,t) →
      Prepared (.capturing rx s) (.saves v s) {r with heap := t}

theorem prepared (ok : setup m = some (handler,r)) : Prepared m handler r := by
  cases m with
  | returning =>
    cases ok
    exact .returning rfl (initial.heap.allocate_fresh (proto 0)) (initial.heap.node_allocate (proto 0))
  | capturing rx s =>
    rw [setup] at ok
    split at ok
    next valid =>
      obtain ⟨⟨_,_⟩,built,rest⟩ := Assign.bind_some_iff.mp ok
      cases rest
      exact .capturing valid (StringFlags.allocated initial rx) built
    next => cases ok

structure Hook where
  id : ObjectId
  handler : Handler

def install (m : Mode) : Option (Hook × StringFlags.Realm) := do
  let (handler,r) ← setup m
  let (id,t) := r.heap.allocate {}
  let (.normal true,u) ← Objects.set (getter r.scope) t prototype matchingKey
      (.object id) (.object prototype) 3 | none
  return (⟨id,handler⟩,{r with heap := u})

def Installed (m : Mode) (f : Hook) (t : StringFlags.Realm) :=
  ∃ r, Prepared m f.handler r ∧
    f.id = (r.heap.allocate {}).1 ∧ r.heap.node f.id = none ∧
    Objects.Set (getter r.scope) (r.heap.allocate {}).2 prototype matchingKey
      (.object f.id) (.object prototype) 3 (.normal true,t.heap) ∧ t.scope = r.scope

theorem installed (ok : install m = some (f,t)) : Installed m f t := by
  obtain ⟨⟨handler,r⟩,built,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,assigned,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next =>
    cases rest
    exact ⟨r,prepared built,rfl,r.heap.allocate_fresh {},set_iff.mpr assigned,rfl⟩
  next => cases rest

end JsProof.Test262.StringMatchCreation
