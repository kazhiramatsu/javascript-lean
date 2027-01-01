import FlowWorld

/-!
Lexical environments for arrow functions. The original frame and any
escaping arrows retain the same location for each writable binding.
A second capture reuses existing locations. Immutable values can be
copied because object identities are themselves references to the heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

namespace Env

def shareFrame : Frame → CellStore → Frame × CellStore
  | [], vs => ([],vs)
  | ⟨x,.direct v,true⟩ :: rest, vs =>
    let t := shareFrame rest (vs ++ [some v])
    (⟨x,.shared vs.length,true⟩ :: t.1,t.2)
  | c :: rest, vs =>
    let t := shareFrame rest vs
    (c :: t.1,t.2)

def share : List Frame → CellStore → List Frame × CellStore
  | [], vs => ([],vs)
  | frame :: fs, vs =>
    let t := shareFrame frame vs
    let u := share fs t.2
    (t.1 :: u.1, u.2)

/-- The lexical for header creates a distinct writable binding on every
iteration. The update runs after the copy, even on continue. -/
def advance (x : String) (s : World) : Option World := do
  let [⟨name,place,true⟩] :: fs := s.frames | none
  if name ≠ x then none else
    let v ← (read s.heap.extra.cells place).join
    some {s with frames := [⟨name,.direct v,true⟩] :: fs}

end Env

namespace Closure

def save (s : World) (params : List String) (body : List Stmt)
    (name : Option Values.Text) : Closure :=
  ⟨params,body,name,s.receiver,(Env.share s.frames s.heap.extra.cells).1,.lexical⟩

/-- Define length before name with the flags used by SetFunctionLength
and SetFunctionName. Function.prototype is opaque, so clients can only
inspect the own descriptors or traverse past unshadowed keys. -/
def surface (params : List String) (name : Option Values.Text) : Objects.Object :=
  { prototype := some 0
    properties := (key "length", .data (num params.length) false false true) ::
      match name with
      | some units => [(key "name", .data (text units) false false true)]
      | none => [] }

def allocate (s : World) (params : List String) (body : List Stmt)
    (name : Option Values.Text) : World :=
  let saved := save s params body name
  let id := s.heap.nodes.length
  let slots := {s.heap.extra with
    closures := (id,saved) :: s.heap.extra.closures
    cells := (Env.share s.frames s.heap.extra.cells).2}
  let h := (s.heap.allocate (surface params name)).2
  {s with heap := {h with extra := slots}, frames := saved.frames}

def create (params : List String) (body : List Stmt) (name : Option Values.Text) : Action Val :=
  .read fun s => .write (allocate s params body name)
    (Act.pure (.object s.heap.nodes.length))

/-- In a strict call there is no boxing of a supplied receiver. Only
an arrow keeps the receiver of the surrounding execution. -/
def effective (fn : Closure) (supplied : Val) : Val :=
  match fn.mode with
  | .lexical => fn.receiver
  | .ordinary | .method _ | .classCtor _ | .revoker _ | .proxyCall .. => supplied

/-- The effective receiver and captured frames replace the caller's frames
for this invocation. Both normal return and throw keep the final store. -/
def enter (fn : Closure) (args : List Val) (body : Action Val) (supplied : Val := .undef) :
    Action Val :=
  .read fun s =>
    .write ⟨s.heap,Env.params fn.params args :: fn.frames,fn.effective supplied⟩ (body.bind fun out =>
      .read fun t => .write {s with heap := t.heap} (.done out))

theorem saved (s : World) (params body name) :
    closureAt (allocate s params body name).heap s.heap.nodes.length =
      some (save s params body name) := by
  change Slots.findClosure _ ((_ , _) :: _) = _
  rw [Slots.findClosure,ite_eq_left rfl]

theorem fresh (s : World) (params body name) :
    (allocate s params body name).heap.nodes.length = s.heap.nodes.length + 1 := by
  simp [allocate,Objects.Heap.allocate]

theorem preserves (s : World) (params body name) {i : Nat} (old : i < s.heap.nodes.length) :
    closureAt (allocate s params body name).heap i = closureAt s.heap i := by
  change Slots.findClosure i ((_, _) :: _) = _
  rw [Slots.findClosure,ite_eq_right (Nat.ne_of_lt old)]
  rfl

theorem callable {m : Module} {s : World} (params body name)
    (freshSlot : Module.callableAt m s.heap.nodes.length = none) :
    Module.callableIn m (allocate s params body name).heap s.heap.nodes.length =
      some ⟨name,params.length⟩ := by
  rw [Module.callableIn, freshSlot, saved]
  rfl

end Closure
end JsProof.Flow
