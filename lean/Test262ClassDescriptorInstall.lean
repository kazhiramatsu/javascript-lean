import Test262ClassDescriptorRead

/-!
Reuse ClassShape for the actual [[DefineOwnProperty]] operation, including
accessor pair merging. The extra table attaches the source body to each
fresh function identity. No body is invoked while the class is installed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open ClassShape (Name)
open ClassStatic (Kind)
open IntrinsicOwn (Part)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)

structure Closure where
  fn : ClassShape.Function
  body : Body

structure Class where
  name : String
  layout : Layout
  cell : Bool
  parent : Option (ObjectId × Bool)

structure Scope where
  classes : List Class := []
  functions : List Closure := []

structure Machine where
  heap : World
  scope : Scope := {}

def Entry.shape (e : Entry) : ClassShape.Member :=
  let code := match e.body with
    | .simple b => b
    | _ => .empty
  ⟨e.shared,e.name,e.kind,code⟩

def Entry.bind (l : Layout) (m : Machine) (e : Entry) : Option Machine := do
  let ⟨h,[fn]⟩ ← ClassShape.place l ⟨m.heap,[]⟩ e.shape | none
  let funcs := ⟨fn,e.body⟩ :: m.scope.functions
  return ⟨h,{m.scope with functions := funcs}⟩

def install (l : Layout) (m : Machine) : List Entry → Option Machine
  | [] => some m
  | x::xs => do install l (← x.bind l m) xs

def Bound (l : Layout) (m : Machine) (x : Entry) (z : Machine) :=
  ∃ fn h, ClassShape.Placed l ⟨m.heap,[]⟩ x.shape ⟨h,[fn]⟩ ∧
    fn.home = x.shape.home l ∧ fn.kind = x.kind ∧
    z = ⟨h,{m.scope with functions := ⟨fn,x.body⟩::m.scope.functions}⟩

inductive Installed (l : Layout) : Machine → List Entry → Machine → Prop where
  | nil {m} : Installed l m [] m
  | cons {m u t x xs} : Bound l m x u → Installed l u xs t → Installed l m (x::xs) t

variable {m t : Machine} {x : Entry} {l : Layout} {xs : List Entry}

theorem bind_iff : x.bind l m = some t ↔ Bound l m x t := by
  constructor
  · intro ok
    obtain ⟨⟨h,fs⟩,ran,done⟩ := unpack ok
    have placed := ClassShape.place_iff.mp ran
    obtain ⟨fn,home,kind,_,same⟩ := placed.installs
    change fs = [fn] at same
    cases same
    cases done
    exact ⟨_,_,placed,home,kind,rfl⟩
  · rintro ⟨_,_,step,_,_,rfl⟩
    exact repack (ClassShape.place_iff.mpr step) rfl

theorem install_iff : install l m xs = some t ↔ Installed l m xs t := by
  constructor
  · intro ok
    induction xs generalizing m with
    | nil => cases ok;exact .nil
    | cons _ _ ih =>
      obtain ⟨_,one,rest⟩ := unpack ok
      exact .cons (bind_iff.mp one) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | cons first _ rest => exact repack (bind_iff.mpr first) rest

theorem Installed.count (ok : Installed l m xs t) :
    t.scope.functions.length = m.scope.functions.length + xs.length ∧
    t.scope.classes = m.scope.classes := by
  induction ok with
  | nil => exact ⟨rfl,rfl⟩
  | cons first _ ih =>
    obtain ⟨_,_,_,_,_,rfl⟩ := first
    rw [ih.1,List.length_cons,Nat.add_succ]
    exact ⟨Nat.succ_add _ _,ih.2⟩

def Scope.find (s : Scope) (x : String) := s.classes.find? (fun c => decide (c.name = x))
def Scope.resolve (s : Scope) (id : ObjectId) := s.functions.find? (fun c => decide (c.fn.id = id))

def initial (slots : Bool) : Machine :=
  let h := ClassShape.realm
  if slots then
    ⟨put (put (put (put h "x" .undef) "y" .undef) "staticX" .undef) "staticY" .undef,{}⟩
  else ⟨h,{}⟩

def parent (m : Machine) (derived : Bool) :
    Option (ClassDefinition.Parent × Option (ObjectId × Bool) × World) := do
  if !derived then return (ClassStatic.ordinaryParent,none,m.heap)
  let b ← m.scope.find "B"
  guard b.parent.isNone
  let (p,t) ← ClassBuild.extendsParent m.heap b.layout.ctor
  return (p,some (b.layout.ctor,b.cell),t)

def register (m : Machine) (c : Class) : Machine :=
  ⟨put m.heap c.name (.object c.layout.ctor),{m.scope with classes := c::m.scope.classes}⟩

def declare (m : Machine) (d : Declaration) : Option Machine := do
  guard (m.scope.find d.name).isNone
  let (p,base,t) ← parent m d.parent
  let (cls,u) ← ClassBuild.build t d.name p
  let installed ← install cls ⟨u,m.scope⟩ d.entries
  return register installed ⟨d.name,cls,d.cell,base⟩

def Declared (m : Machine) (d : Declaration) (t : Machine) :=
  (m.scope.find d.name).isNone = true ∧
  ∃ p base h cls u installed, parent m d.parent = some (p,base,h) ∧
    ClassBuild.build h d.name p = some (cls,u) ∧
    Installed cls ⟨u,m.scope⟩ d.entries installed ∧
    t = register installed ⟨d.name,cls,d.cell,base⟩

theorem declare_iff {d : Declaration} : declare m d = some t ↔ Declared m d t := by
  constructor
  · intro ok
    obtain ⟨_,free,ok⟩ := unpack ok
    obtain ⟨⟨_,_,_⟩,base,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,cls,ok⟩ := unpack ok
    obtain ⟨_,placed,done⟩ := unpack ok
    cases done
    exact ⟨guarded free,_,_,_,_,_,_,base,cls,install_iff.mp placed,rfl⟩
  · rintro ⟨free,_,_,_,_,_,_,base,cls,placed,rfl⟩
    exact repack (x := ()) (by rw [free];rfl)
      (repack base (repack cls (repack (install_iff.mpr placed) rfl)))
end JsProof.Test262.ClassDescriptor
