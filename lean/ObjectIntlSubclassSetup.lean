import ObjectIntlPrototype
import ObjectTemporalTargetClass
import ObjectLineage
import ObjectIntlOptions

/-!
Re-use the common class/prototype allocation and heritage relation.
Only the two unbranded pushes are used, so no Temporal payloads exist.
The method and Function.prototype.call remain actual distinct heap values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Subclass
open Options (field)
open Temporal.Target (prototypeObject classObject Class grow parent parentOf plain inherit selected)
open ConstructorRealm (protoKey instanceObject)

abbrev Memory := Heap Unit
def functionPrototype : Object :=
  ({prototype:=some 0} : Object).put (field "call") (.data (.object 5) true false true)
def method : Object := {prototype:=some 1}
def property (accessor : Bool) := if accessor then Descriptor.accessor (some 4) none false true
  else .data (.object 4) true false true
def proto (name : String) (accessor : Bool) :=
  (prototypeObject 0 3).put (field name) (property accessor)
def ctor := classObject 1 2
def basis (name : String) (accessor : Bool) : Temporal.World Unit :=
  ⟨⟨[{},functionPrototype,proto name accessor,ctor,method,method],()⟩,fun _ => none,0⟩

def formed (name : String) (accessor : Bool) := grow (basis name accessor) 3 2
def start (name : String) := (formed name false).heap

structure Heritage (name : String) (accessor : Bool) : Prop where
  select : ClassDefinition.select (inherit 3 1) (basis name accessor).heap (.object 3) =
    some (.normal ⟨3,some 2⟩,(basis name accessor).heap)
  classCreated : Class (basis name accessor) 3 2 7 6 (formed name accessor)
  parentOfPrototype : parent (formed name accessor).heap 6 =
    some (.normal (some 2),(formed name accessor).heap)

theorem formedClass (name : String) (accessor : Bool) : Heritage name accessor := by
  have get : Get plain (basis name accessor).heap 3 protoKey (.object 3) 1
      (.normal (.object 2),(basis name accessor).heap) :=
    ⟨_,.own (o:=ctor) rfl (Object.own_put _ _ _),.data⟩
  obtain ⟨_,_,_,prev⟩ := Temporal.World.push_state (basis name accessor) (prototypeObject 2 7) none
  obtain ⟨_,_,_,next⟩ := Temporal.World.push_state
    ((basis name accessor).push (prototypeObject 2 7) none) (classObject 3 6) none
  exact ⟨selected _ get,⟨rfl,rfl,by decide,rfl,rfl,rfl,Temporal.World.append prev next⟩,rfl⟩

def ops : ConstructorRealm.Ops Unit := ⟨plain,fun _ => none,1⟩
def fallback : ConstructorRealm.Default := fun _ => 2

def created (h : Memory) (protoId : ObjectId) :=
  (h.allocate (instanceObject protoId)).2

def Uses (s : Service) (h : Memory) (target protoId : ObjectId) (args : List Value) : Prop :=
  ∀ (A : Type) (k : Allocate.Initializer Unit A),
    Allocate.begin s 3 (some target) args h (Allocate.ordinary ops) ops fallback k =
      k h.nodes.length args (created h protoId)

theorem uses (s : Service) (args : List Value) {h : Memory} {c p}
    (read : Get plain h c protoKey (.object c) 1 (.normal (.object p),h)) :
    Uses s h c p args := by
  intro A k
  have hit := ConstructorRealm.own_object (op:=ops) (fallback:=fallback) read
  rw [Allocate.begin,invoked,Allocate.ordinary_agrees,instanceAt,hit]
  rfl

theorem directs (s : Service) (name : String) (args : List Value) :
    Uses s (start name) 3 2 args :=
  uses s args ⟨_,.own (o:=ctor) rfl (Object.own_put _ _ _),.data⟩

theorem derived (s : Service) (name : String) (args : List Value) :
    Uses s (start name) 7 6 args ∧ Uses s (created (start name) 2) 7 6 args :=
  ⟨uses s args ⟨_,.own (o:=classObject 3 6) rfl (Object.own_put _ _ _),.data⟩,
   uses s args ⟨_,.own (o:=classObject 3 6) rfl (Object.own_put _ _ _),.data⟩⟩

/-- The ECMAScript function [[Call]] class gate precedes the body and any
super invocation. Normal construction preserves newTarget and prepends
nothing to the user-supplied argument list. -/
def classBody {A} (target : Option ObjectId) (args : List Value) (h : Memory)
    (k : ObjectId → List Value → Memory → Option (Outcome Unit A)) : Option (Outcome Unit A) :=
  match target with
  | none => some (.typeError,h)
  | some t => k t args h

theorem forbidden (h : Memory) (args : List Value) (A)
    (k : ObjectId → List Value → Memory → Option (Outcome Unit A)) :
    classBody none args h k = some (.typeError,h) := rfl

end JsProof.Objects.Intl.Subclass
