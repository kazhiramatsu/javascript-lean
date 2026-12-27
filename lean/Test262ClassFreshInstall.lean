import Test262ClassFreshSyntax

/-!
ECMA-262 (2025), 9.2.1.2, 10.2 and 15.7.14. The constructor
object supplies the unique scope identity for this class evaluation.
Fresh methods close over the complete private environment and their
home object. Instance construction installs the already allocated
method identities. A new evaluation allocates a new environment.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fresh
open Values Objects

abbrev V := Objects.Value
abbrev Env := List PrivateScope.Scope

structure Context where
  owner : ObjectId
  proto : ObjectId
  env : Env
  captured : Option ObjectId
  child : Option Inner
  deriving Repr

structure Closure where
  ctx : Context
  item : Item
  deriving Repr

def Closure.home (f : Closure) : ObjectId :=
  if f.item.isStatic then f.ctx.owner else f.ctx.proto

structure ClassInfo where
  cls : Installed
  env : Env
  field : Option Inner
  deriving Repr

structure World where
  heap : Store := Classes.empty
  functions : List (ObjectId × Closure) := []
  classes : List (ObjectId × ClassInfo) := []
  locals : List (String × V) := []
  deriving Repr

def World.bind (w : World) (key : String) (v : V) : World :=
  {w with locals := (key,v)::w.locals}

def World.object (w : World) (name : String) : Option ObjectId := do
  let .object id ← lookup name w.locals | none
  return id

def name : Key := .string [110,97,109,101]
def length : Key := .string [108,101,110,103,116,104]

def Item.display (item : Item) : String :=
  let label := if item.hidden then "#" ++ item.label else item.label
  match item.role with
  | .getter => "get " ++ label
  | .setter => "set " ++ label
  | _ => label

def methodObject (label : Text) (n : Nat) : Object :=
  {properties := [(length,.data (.primitive (.number (.ofNat n))) false false true),
                  (name,.data (.primitive (.text label)) false false true)]}

def World.method (w : World) (c : Closure) : Option (ObjectId × World) := do
  let .string label ← nameKey c.item.display | none
  let (fid,h) := w.heap.allocate (methodObject label c.item.arity)
  return (fid,{w with heap := h,functions := (fid,c)::w.functions})

theorem method_name (label : Text) (n : Nat) :
    (methodObject label n).own name = some (.data (.primitive (.text label)) false false true) := by
  rfl

theorem method_length (label : Text) (n : Nat) :
    (methodObject label n).own length = some (.data (.primitive (.number (.ofNat n))) false false true) := by
  rfl

theorem new_method {w : World} {c fid next} (ok : w.method c = some (fid,next)) :
    fid = w.heap.nodes.length ∧ w.heap.node fid = none ∧
    lookup fid next.functions = some c ∧
    ∃ label, nameKey c.item.display = some (.string label) ∧
      next.heap.node fid = some (methodObject label c.item.arity) := by
  rw [World.method] at ok
  obtain ⟨key,named,ok⟩ := splitBind ok
  cases key with
  | symbol _ => cases ok
  | string label =>
    cases ok
    let fn := methodObject label c.item.arity
    refine ⟨rfl,w.heap.allocate_fresh fn,?_,label,named,w.heap.node_allocate fn⟩
    change lookup w.heap.nodes.length
      ((w.heap.nodes.length,c)::w.functions) = some c
    rw [lookup,ite_eq_left rfl]

def register (ctx : Context) (layout : Layout) (w : World) (item : Item) :
    Option (Layout × World) := do
  if item.role == .field then
    let .constant d := item.body | none
    let field : Field := ⟨item.label,true,.value (.literal d)⟩
    return (layout.update item.isStatic (fun l => {l with fields := l.fields ++ [field]}),w)
  let c : Closure := ⟨ctx,item⟩
  let (fid,after) ← w.method c
  if item.hidden then
    let slot := match item.role with
      | .getter => Slot.getter fid
      | .setter => Slot.setter fid
      | _ => Slot.method fid
    let add := fun (l : Layer) => {l with methods := l.methods ++ [(item.label,slot)]}
    return (layout.update item.isStatic add,after)
  let h ← define after.heap c.home item.label (.data (.object fid) true false true)
  return (layout,{after with heap := h})

def installItems (ctx : Context) (layout : Layout) (w : World) :
    List Item → Option (Layout × World)
  | [] => some (layout,w)
  | i::rest => do
    let (after,next) ← register ctx layout w i
    installItems ctx after next rest

def innerField : Option Inner → Option Inner
  | some c => if c.factory then none else some c
  | none => none

def build (w : World) (parent : Option Installed) (outer : Env)
    (self : Option ObjectId) (shape : Shape) : Option (ClassInfo × World) := do
  let (layout,h) ← links w.heap parent
  let env := PrivateScope.Scope.mk layout.ctor (names shape.items) :: outer
  let ctx := Context.mk layout.ctor layout.proto env self shape.child
  let (done,next) ← installItems ctx layout {w with heap := h} shape.items
  let (.normal (),h) ← initLayer (applyCode 0) layout.ctor next.heap done.perClass | none
  let info : ClassInfo :=
    ⟨⟨layout.ctor,layout.proto,inherited parent ++ [done.perInstance]⟩,env,innerField shape.child⟩
  return (info,{next with heap := h,classes := (layout.ctor,info)::next.classes})

theorem linked {h parent layout next} (ok : links h parent = some (layout,next)) :
    layout.ctor = h.nodes.length ∧ layout.proto = h.nodes.length + 1 := by
  rw [links] at ok
  obtain ⟨_,_,ok⟩ := splitBind ok
  obtain ⟨_,_,ok⟩ := splitBind ok
  cases ok
  constructor
  · rfl
  · change (h.nodes ++ [({prototype := parent.map Installed.ctor} : Object)]).length = _
    rw [List.length_append]
    rfl

theorem lexical {w parent outer self shape info next}
    (ok : build w parent outer self shape = some (info,next)) :
    info.cls.ctor = w.heap.nodes.length ∧ info.cls.proto = w.heap.nodes.length + 1 ∧
    info.env = ⟨info.cls.ctor,names shape.items⟩::outer ∧
    lookup info.cls.ctor next.classes = some info := by
  rw [build] at ok
  obtain ⟨⟨layout,h⟩,created,ok⟩ := splitBind ok
  obtain ⟨⟨done,after⟩,_,ok⟩ := splitBind ok
  obtain ⟨⟨status,last⟩,_,ok⟩ := splitBind ok
  cases status with
  | normal u =>
    cases u
    cases ok
    obtain ⟨ctor,proto⟩ := linked created
    refine ⟨ctor,proto,rfl,?_⟩
    rw [lookup,ite_eq_left rfl]
  | _ => cases ok

-- Registration checks the new class's own live allocation. This makes
-- freshness available at the next factory call even when no instance is
-- constructed between evaluations.
def evaluate (w : World) (parent : Option ClassInfo) (outer : Env)
    (self : Option ObjectId) (shape : Shape) : Option (ClassInfo × World) := do
  guard (parent.all fun cls => cls.field.isNone)
  let (info,next) ← build w (parent.map ClassInfo.cls) outer self shape
  if info.cls.ctor < next.heap.nodes.length then return (info,next) else none

theorem evaluated {w parent outer self shape info next}
    (ok : evaluate w parent outer self shape = some (info,next)) :
    build w (parent.map ClassInfo.cls) outer self shape = some (info,next) ∧
      info.cls.ctor < next.heap.nodes.length := by
  rw [evaluate] at ok
  obtain ⟨_,_,ok⟩ := splitBind ok
  obtain ⟨⟨cls,after⟩,ran,ok⟩ := splitBind ok
  change (if cls.cls.ctor < after.heap.nodes.length then some (cls,after)
    else none) = some (info,next) at ok
  split at ok
  · rename_i live
    cases ok
    exact ⟨ran,live⟩
  · cases ok

theorem reevaluated {w parent outer self shape a b between final}
    (first : evaluate w parent outer self shape = some (a,between))
    (second : evaluate between parent outer self shape = some (b,final)) :
    a.cls.ctor < b.cls.ctor ∧
      a.env = ⟨a.cls.ctor,names shape.items⟩ :: outer ∧
      b.env = ⟨b.cls.ctor,names shape.items⟩ :: outer := by
  obtain ⟨born,older⟩ := evaluated first
  obtain ⟨born',_⟩ := evaluated second
  exact ⟨(lexical born').1.symm ▸ older,(lexical born).2.2.1,(lexical born').2.2.1⟩
end JsProof.Test262.Classes.Fresh
