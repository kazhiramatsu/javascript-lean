import Test262ClassShapeInstall
import Test262ThrowTypeRealm

/-!
A named class expression retains an inner immutable name and exports
only its assigned outer binding. The derived declaration reads the base
constructor's prototype before allocating either child object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassShape
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Objects.ClassDefinition (Parent Heritage Defined method)
open JsProof.Test262.Runtime (Lexeme)
open ClassStatic (blank)
open Classes.Restricted (RestrictedKey)

structure Scope where
  declaration : Declaration
  layout : Layout
  functions : List Function

def Scope.localName (s : Scope) : Option String :=
  if s.declaration.expression then s.declaration.inner else some s.declaration.name

def Scope.inside (s : Scope) (name : String) : Option V :=
  if s.localName = some name then some (.object s.layout.ctor) else none

def poison := SuperErrors.initial.nodes.length

def poisonBody : Object :=
  {prototype := some ObjectBox.Brand.function.prototype,extensible := false,
   properties := [(key "length",.data (num 0) false false false),
                  (key "name",.data (str "") false false false)]}

def functionProto := ObjectBox.Brand.function.prototype

def protectedProto :=
  ThrowType.addRestricted (ObjectBox.prototype .function) (ThrowType.standard poison)

def realm : World :=
  (SuperErrors.initial.allocate poisonBody).2.setNode functionProto protectedProto

def forbiddenDescriptor : Descriptor := .accessor (some poison) (some poison) false true

theorem protected_slot (k : RestrictedKey) :
    realm.node functionProto = some protectedProto ∧
    protectedProto.own (key k.text) = some forbiddenDescriptor := by
  constructor
  · rfl
  · cases k with
    | caller => exact ThrowType.installed _ _ .caller
    | arguments => exact ThrowType.installed _ _ .arguments

def Program.initial (p : Program) : World :=
  match p.start with
  | none => realm
  | some n => put realm "x" (num n)

def parent (h : World) (derived : Bool) : Option (Parent × World) := do
  if derived then
    let (a,t) ← blank h "A"
    return ← ClassBuild.extendsParent (put t "A" (.object a.ctor)) a.ctor
  return (ClassStatic.ordinaryParent,h)

def ParentPrepared (h : World) (derived : Bool) (p : Parent) (t : World) :=
  match derived with
  | false => p = ClassStatic.ordinaryParent ∧ h = t
  | true => ∃ a u, blank h "A" = some (a,u) ∧
    ClassDefinition.Selected (ClassBuild.base a.ctor) (put u "A" (.object a.ctor))
      (.object a.ctor) (.normal p,t)

def Declaration.display (d : Declaration) := d.inner.getD d.name

def Program.setup (p : Program) : Option (Scope × World) := do
  let (base,h) ← parent p.initial p.cls.derived
  let (cls,u) ← ClassBuild.build h p.cls.display base
  let s ← install cls ⟨u,[]⟩ p.cls.members
  return (⟨p.cls,cls,s.functions⟩,put s.heap p.cls.name (.object cls.ctor))

def Ready (p : Program) (s : Scope) (w : World) :=
  ∃ base h cls u r, ParentPrepared p.initial p.cls.derived base h ∧
    ClassBuild.build h p.cls.display base = some (cls,u) ∧
    Installed cls ⟨u,[]⟩ p.cls.members r ∧
    s = ⟨p.cls,cls,r.functions⟩ ∧ w = put r.heap p.cls.name (.object cls.ctor)

def Scope.binding (s : Scope) (h : World) (name : String) : Option V := do
  if s.declaration.name = name then
    guard (decide (ObjectBox.lookup h name = some (.object s.layout.ctor)))
    return str "function"
  guard (decide (s.localName = some name))
  guard (decide (ObjectBox.lookup h name = none))
  return str "undefined"

variable {p : Program} {s : Scope} {h u w : World} {derived : Bool}
  {base : Parent} {x : String}

theorem parent_iff : parent h derived = some (base,u) ↔ ParentPrepared h derived base u := by
  cases derived with
  | false =>
    constructor
    · intro ok; cases ok; exact ⟨rfl,rfl⟩
    · rintro ⟨rfl,rfl⟩;rfl
  | true =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,built,ran⟩ := unpack ok
      exact ⟨_,_,built,ClassBuild.extends_iff.mp ran⟩
    · rintro ⟨_,_,built,ran⟩
      exact repack built (ClassBuild.extends_iff.mpr ran)

theorem ready_iff : p.setup = some (s,w) ↔ Ready p s w := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,base,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,cls,ok⟩ := unpack ok
    obtain ⟨_,placed,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,_,_,parent_iff.mp base,cls,install_iff.mp placed,rfl,rfl⟩
  · rintro ⟨_,_,_,_,_,base,cls,placed,rfl,rfl⟩
    exact repack (parent_iff.mpr base) (repack cls (repack (install_iff.mpr placed) rfl))

theorem Ready.count (ok : Ready p s w) :
    s.functions.length = p.cls.members.length := by
  obtain ⟨_,_,_,_,_,_,_,installed,rfl,_⟩ := ok
  rw [installed.count]
  exact Nat.zero_add _

theorem visible (named : s.declaration.name = x) (present : ObjectBox.lookup h x =
    some (.object s.layout.ctor)) : s.binding h x = some (str "function") := by
  unfold Scope.binding
  rw [ite_eq_left named,decide_eq_true present]; rfl

theorem hidden (distinct : s.declaration.name ≠ x) (inner : s.localName = some x)
    (absent : ObjectBox.lookup h x = none) :
    s.inside x = some (.object s.layout.ctor) ∧ s.binding h x = some (str "undefined") := by
  constructor
  · unfold Scope.inside; rw [ite_eq_left inner]
  · unfold Scope.binding
    rw [ite_eq_right distinct,decide_eq_true inner,decide_eq_true absent]; rfl
end JsProof.Test262.ClassShape
