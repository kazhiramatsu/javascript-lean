import FlowClassFreshWorld

/-!
Each closure stores its lexical environment at creation. Private methods
queue the allocated identity for later installation. Public methods are
immediately defined on the corresponding home object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

variable {α : Type} {enter : Handler} {s t : World} {fn : Closure} {id : ObjectId}

theorem following {W Q R A B : Type} {sys : Flow.System W Q R}
    {x : Flow.Plan W Q R A} {k : A → Flow.Plan W Q R B}
    {f : Flow.Effect.Step W A} {w u : W} {b : B} (first : Implements sys x f) :
    Runs sys (x.bind k) w b u ↔ match f w with
      | some (a,next) => Runs sys (k a) next b u
      | none => False := by
  rw [Runs.bind_iff]
  cases used : f w with
  | none =>
    constructor
    · rintro ⟨_,_,start,_⟩; cases used.symm.trans (first.mp start)
    · intro bad; cases bad
  | some pair =>
    obtain ⟨a,next⟩ := pair
    constructor
    · rintro ⟨_,_,start,rest⟩; cases used.symm.trans (first.mp start); exact rest
    · exact fun ran => ⟨_,_,first.mpr used,ran⟩

def method (fn : Closure) : Task ObjectId :=
  choose (nameKey fn.item.display) fun
    | .string label => .read fun w =>
      let (id,h) := w.heap.allocate (methodObject label fn.item.arity)
      .write {w with heap := h,functions := (id,fn)::w.functions} (.done id)
    | _ => .blocked "expected a string method name"

theorem method_iff (fn : Closure) :
    Implements (system enter) (method fn) (fun s => s.method fn) := by
  intro s out t
  dsimp only [method,World.method]
  cases nameKey fn.item.display with
  | none => exact Implements.blocked _
  | some key =>
    cases key with
    | symbol => exact Implements.blocked _
    | string label =>
      dsimp only [choose,Option.bind_eq_bind,Option.bind_some]
      rw [Runs.read_iff,Runs.write_iff,Runs.done_iff]
      exact ⟨fun ⟨rfl,rfl⟩ => rfl,fun ok => by cases ok; exact ⟨rfl,rfl⟩⟩

theorem method_capture (run : Runs (system enter) (method fn) s id t) :
    s.heap.node id = none ∧ lookup id t.functions = some fn ∧
    ∃ label, nameKey fn.item.display = some (.string label) ∧
      t.heap.node id = some (methodObject label fn.item.arity) :=
  (new_method ((method_iff fn).mp run)).2

def defineProperty (i : ObjectId) (name : String) (d : Descriptor) (v : α) : Task α :=
  setup (ClassFlow.commit (fun h => define h i name d) v)

theorem define_iff (i : ObjectId) (name : String) (d : Descriptor) (v : α) :
    Implements (system enter) (defineProperty i name d v)
      (fun w => do let h ← define w.heap i name d; return (v,{w with heap := h})) := by
  intro w out after
  rw [defineProperty,setup_iff]
  dsimp only
  constructor
  · rintro ⟨_,step,rfl⟩
    rw [ClassFlow.commit,Runs.read_iff,ClassFlow.choose_iff] at step
    obtain ⟨_,found,done⟩ := step
    rw [Runs.write_iff,Runs.done_iff] at done
    obtain ⟨rfl,rfl⟩ := done
    rw [found]
    rfl
  · intro ok
    obtain ⟨h,found,endState⟩ := splitBind ok
    cases endState
    exact ⟨_,.read (ClassFlow.choose_iff.mpr ⟨_,found,.write .done⟩),rfl⟩

def publish (l : Layout) (fn : Closure) (id : ObjectId) : Task Layout :=
  if fn.item.hidden then
    let slot := match fn.item.role with
      | .getter => Slot.getter id
      | .setter => Slot.setter id
      | _ => Slot.method id
    .done (l.update fn.item.isStatic
      (fun lay => {lay with methods := lay.methods ++ [(fn.item.label,slot)]}))
  else defineProperty fn.home fn.item.label (.data (.object id) true false true) l

def register (ctx : Context) (l : Layout) (item : Item) : Task Layout :=
  if item.role == .field then
    match item.body with
    | .constant d =>
      let field : Field := ⟨item.label,true,.value (.literal d)⟩
      .done (l.update item.isStatic (fun lay => {lay with fields := lay.fields ++ [field]}))
    | _ => .blocked "expected a constant field"
  else
    let fn : Closure := ⟨ctx,item⟩
    (method fn).bind (publish l fn)

theorem register_iff (ctx : Context) (l : Layout) (item : Item) :
    Implements (system enter) (register ctx l item) (fun w => Fresh.register ctx l w item) := by
  intro w out after
  dsimp only [register,Fresh.register]
  by_cases isField : (item.role == .field) = true
  · rw [ite_eq_left isField,ite_eq_left isField]
    cases item.body with
    | constant => exact Implements.done _
    | _ => exact Implements.blocked _
  · rw [ite_eq_right isField,ite_eq_right isField,following (method_iff _)]
    cases w.method ⟨ctx,item⟩ with
    | none => exact ⟨False.elim,fun bad => by cases bad⟩
    | some pair =>
      obtain ⟨id,next⟩ := pair
      dsimp only [publish,Option.bind_eq_bind,Option.bind_some]
      cases item.hidden with
      | true => exact Implements.done _
      | false => exact define_iff _ _ _ _

def items (ctx : Context) (l : Layout) : List Item → Task Layout
  | [] => .done l
  | i :: rest => (register ctx l i).bind fun next => items ctx next rest

theorem items_iff (ctx : Context) (l : Layout) (xs : List Item) :
    Implements (system enter) (items ctx l xs) (fun w => installItems ctx l w xs) := by
  induction xs generalizing l with
  | nil => exact Implements.done _
  | cons item rest ih => exact then_iff (register_iff ctx l item) ih

end JsProof.Test262.Classes.FreshFlow
