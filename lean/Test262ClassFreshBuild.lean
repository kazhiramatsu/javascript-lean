import Test262ClassFreshInstall

/-!
A field evaluating a class literal creates a new class for each
receiver. A method returning a nested class captures the receiver only
at the call. Extending the outer class and closing over it are distinct
operations. Neither operation aliases an instance's private storage.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fresh
open Values Objects

abbrev Answer (α : Type) := Objects.Completion α × World

def noCalls : Calls Memory := fun _ _ _ h => (.throwValue .undef,h)

def getValue (w : World) (receiver : ObjectId) (key : String) : Option V := do
  let k ← nameKey key
  let (.normal v,_) ← Objects.get noCalls w.heap receiver k (.object receiver)
    w.heap.nodes.length | none
  return v

def World.classInfo (w : World) (name : String) : Option ClassInfo := do
  let id ← w.object name
  lookup id w.classes

def Definition.start (d : Definition) (w : World) : Option World := do
  let parent ← match d.parent with
    | none => some none
    | some key => (w.classInfo key).map some
  let (cls,next) ← evaluate w parent [] none d.shape
  return next.bind d.name (.object cls.cls.ctor)

def parentOf (w : World) (owner : ObjectId) (c : Inner) : Option (Option ClassInfo) :=
  if c.derived then (lookup owner w.classes).map some else some none

def innerClass (w : World) (env : Env) (owner receiver : ObjectId) (c : Inner) :
    Option (ClassInfo × World) := do
  let parent ← parentOf w owner c
  evaluate w parent env (if c.capture then some receiver else none) ⟨c.items,none⟩

def defineChild (w : World) (cls : ClassInfo) (id : ObjectId) : Option World := do
  let some c := cls.field | return w
  let (child,next) ← innerClass w cls.env cls.cls.ctor id c
  let h ← define next.heap id c.key (.fresh (.object child.cls.ctor))
  return {next with heap := h}

def create (w : World) (cls : ClassInfo) : Option (ObjectId × World) := do
  let (id,h) := w.heap.allocate {prototype := some cls.cls.proto}
  let (.normal (),next) ← initializeAll (applyCode 0) id h cls.cls.layers | none
  return (id,← defineChild {w with heap := next} cls id)

def Factory.invoke (f : Factory) (w : World) : Option (V × World) := do
  let (cls,next) ← evaluate w none [] none ⟨f.items,none⟩
  if f.instantiate then
    let (id,after) ← create next cls
    return (.object id,after)
  return (.object cls.cls.ctor,next)

def fresh (w : World) (target : String) (member : Option String) : Option (V × World) := do
  let info ← match member with
    | none => w.classInfo target
    | some key => do
      let id ← w.object target
      let .object ctor ← getValue w id key | none
      lookup ctor w.classes
  let (id,next) ← create w info
  return (.object id,next)

def record (w : World) (field : Option (String × Datum)) : Option (V × World) := do
  let properties ← match field with
    | some (label,d) => do pure [(← nameKey label,Descriptor.fresh (.primitive d))]
    | none => some []
  let (id,h) := w.heap.allocate {properties}
  return (.object id,{w with heap := h})

def Atom.eval (w : World) : Atom → Option (V × World)
  | .value d => some (.primitive d,w)
  | .ref key => do return (← lookup key w.locals,w)
  | .fresh target member => Fresh.fresh w target member
  | .record prop => Fresh.record w prop

def evalArgs (w : World) : List Atom → Option (List V × World)
  | [] => some ([],w)
  | x :: xs => do
    let (v,next) ← x.eval w
    let (tail,after) ← evalArgs next xs
    return (v::tail,after)

def Created (w : World) (info : ClassInfo) (id : ObjectId) (after : World) : Prop :=
  let allocated := w.heap.allocate {prototype := some info.cls.proto}
  id = allocated.1 ∧
  ∃ h, initializeAll (applyCode 0) id allocated.2 info.cls.layers = some (.normal (),h) ∧
    defineChild {w with heap := h} info id = some after

theorem created {w info id after} (ok : create w info = some (id,after)) :
    Created w info id after := by
  rw [create] at ok
  obtain ⟨⟨out,h⟩,ran,ok⟩ := splitBind ok
  cases out with
  | normal u =>
    cases u
    obtain ⟨next,done,ok⟩ := splitBind ok
    cases ok
    exact ⟨rfl,h,ran,done⟩
  | _ => cases ok

theorem inner_scope {w env owner receiver c info final}
    (ok : innerClass w env owner receiver c = some (info,final)) :
    info.env = ⟨w.heap.nodes.length,names c.items⟩::env := by
  rw [innerClass] at ok
  obtain ⟨_,_,ran⟩ := splitBind ok
  obtain ⟨fresh,_,scope,_⟩ := lexical (evaluated ran).1
  rw [scope,fresh]

theorem inner_not_inherited {w env owner receiver c info final}
    (noParent : c.derived = false)
    (ok : innerClass w env owner receiver c = some (info,final)) :
    evaluate w none env (if c.capture then some receiver else none)
      ⟨c.items,none⟩ = some (info,final) := by
  rw [innerClass,parentOf,noParent] at ok
  exact ok

theorem factory_class {f : Factory} {w v next} (notInstance : f.instantiate = false)
    (ok : f.invoke w = some (v,next)) :
    ∃ info, evaluate w none [] none ⟨f.items,none⟩ = some (info,next) ∧
      v = .object info.cls.ctor := by
  rw [Factory.invoke] at ok
  obtain ⟨⟨info,after⟩,made,ok⟩ := splitBind ok
  rw [notInstance] at ok
  cases ok
  exact ⟨info,made,rfl⟩

theorem factory_instance {f : Factory} {w v next} (instanceFlag : f.instantiate = true)
    (ok : f.invoke w = some (v,next)) :
    ∃ info after id, evaluate w none [] none ⟨f.items,none⟩ = some (info,after) ∧
      Created after info id next ∧ v = .object id := by
  rw [Factory.invoke] at ok
  obtain ⟨⟨info,after⟩,made,ok⟩ := splitBind ok
  rw [instanceFlag] at ok
  obtain ⟨⟨id,last⟩,obj,ok⟩ := splitBind ok
  cases ok
  exact ⟨info,after,id,made,created obj,rfl⟩

theorem factory_twice {f : Factory} {w v₁ v₂ between final}
    (classes : f.instantiate = false)
    (first : f.invoke w = some (v₁,between))
    (second : f.invoke between = some (v₂,final)) : v₁ ≠ v₂ := by
  obtain ⟨_,made,rfl⟩ := factory_class classes first
  obtain ⟨_,made',rfl⟩ := factory_class classes second
  intro eq
  exact (Nat.ne_of_lt (reevaluated made made').1) (Objects.Value.object.inj eq)
end JsProof.Test262.Classes.Fresh
