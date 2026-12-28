import Test262ResourceMachine

/-! Property reference evaluation obtains the built-in before any
arguments run. Calling the selected method passes that very receiver.
The immediate disposal path cannot consume a user callback. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.ResourceStack
open Objects
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

abbrev Reply := Resources.Reply ResourcePromise.Data
abbrev Answer := Except Resources.Problem V × Machine

def perform (k : Family) (i : ObjectId) (op : Method) (r : Option Resources.Request)
    (h : World) : Option Reply := do
  match op,r with
  | .move,none =>
    match Resources.move k 4 (.object i) h with
    | (.ok j,t) => return (.ok (.object j),t)
    | (.error e,t) => return (.error (.builtin e),t)
  | .dispose,none =>
    match k with
    | .async =>
      let (j,t) ← ResourcePromise.immediate 11 12 (.object i) h
      return (.ok (.object j),t)
    | .sync =>
      let z ← Resources.dispose 14 (fun _ _ => none) (.object i) h
      match z with
      | (.ok (.ok v),t) => return (.ok v,t)
      | (.ok (.error e),t) => return (.error (.thrown e),t)
      | (.error e,t) => return (.error (.builtin e),t)
  | _,some req => Resources.register (hooks k) k (.object i) req h
  | _,_ => none

def ref (k : Family) (m : Machine) (x : String) : Option ObjectId := do
  let .object i ← load k m.heap 2 x | none
  return i

theorem ref_iff {k m x i} :
    ref k m x = some i ↔ Reads k m.heap 2 x (.object i) := by
  unfold ref
  rw [← load_iff]
  cases load k m.heap 2 x with
  | none => simp
  | some v => cases v <;> simp

def call (k : Family) (m : Machine) (x : String) (op : Method) : Option Answer := do
  let i ← ref k m x
  let (name,fn) := op.target k
  guard (load k m.heap i name = some (.object fn))
  let (r,t) ← arguments k m op
  let (ans,u) ← perform k i op r t.heap
  return (ans,{t with heap := u})

def Called (k : Family) (m : Machine) (x : String) (op : Method) (out : Answer) :=
  ∃ i r t ans u,
    Reads k m.heap 2 x (.object i) ∧
    Reads k m.heap i (op.target k).1 (.object (op.target k).2) ∧
    arguments k m op = some (r,t) ∧ perform k i op r t.heap = some (ans,u) ∧
    out = (ans,{t with heap := u})

theorem call_iff {k m x op out} :
    call k m x op = some out ↔ Called k m x op out := by
  constructor
  · intro ok
    obtain ⟨i,base,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,found,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨r,t⟩,args,last⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨ans,u⟩,applied,done⟩ := Assign.bind_some_iff.mp last
    exact ⟨i,r,t,ans,u,ref_iff.mp base,load_iff.mp (gate.mp found),args,applied,
      (Option.some.inj done).symm⟩
  · rintro ⟨i,r,t,ans,u,base,found,args,applied,rfl⟩
    refine Assign.bind_some_iff.mpr ⟨i,ref_iff.mpr base,?_⟩
    refine Assign.bind_some_iff.mpr ⟨(),gate.mpr (load_iff.mpr found),?_⟩
    refine Assign.bind_some_iff.mpr ⟨(r,t),args,?_⟩
    exact Assign.bind_some_iff.mpr ⟨(ans,u),applied,rfl⟩

def isInstance (k : Family) (m : Machine) (x : String) : Option Bool := do
  let i ← ref k m x
  guard (load k m.heap 2 k.name = some (.object 3))
  guard (load k m.heap 3 "prototype" = some (.object 4))
  let o ← m.heap.node i
  Prototypes.walk m.heap 4 o.prototype m.heap.nodes.length

theorem instance_chain {k m x} (ok : isInstance k m x = some true) :
    ∃ i o, Reads k m.heap 2 x (.object i) ∧ m.heap.node i = some o ∧
      Prototypes.leads m.heap o.prototype 4 := by
  obtain ⟨i,base,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,obj,walk⟩ := Assign.bind_some_iff.mp rest
  exact ⟨i,o,ref_iff.mp base,obj,(Prototypes.walk_iff walk).mp rfl⟩

end JsProof.Test262.ResourceStack
