import ObjectIntlSubclassSetup
import ObjectIntlBound
import ObjectArrayDenseForEach

/-!
A projection to the named objects. Indices 6 and 7 are the two input arrays,
8 and 9 reserve identities for Date wrappers, 10 and 14 are the initialized
services. Index 11 is the first captured function. The intermediate result array
is not observable during class formation. It is allocated in the separate array
projection, which reserves identities for both method values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SubclassMethod
open Subclass (Memory method ctor proto created Uses uses)
open Temporal.Target (prototypeObject classObject Class grow plain inherit selected)
open ConstructorRealm (protoKey instanceObject)
open Options (field ascii)
open ArrayCallback.Dense (buffer)

inductive Family where
  | getter (s : Bound.Service)
  | plural
  deriving DecidableEq, Repr, Lean.ToExpr

def Family.service : Family → Service
  | .getter .collator => .collator
  | .getter .number => .number
  | .getter .date => .dateTime
  | .plural => .plural

def Family.key : Family → String
  | .getter s => s.key
  | .plural => "select"

def Family.accessor : Family → Bool
  | .getter _ => true
  | .plural => false

def tags := ["tlh","id","en"]
def locales : List Value := tags.map fun s => .primitive (.text (ascii s))
def funProto : Object :=
  ({prototype:=some 0} : Object).put (field "bind") (.data (.object 5) true false true)
def realm (f : Family) (items : List Value) : Memory :=
  ⟨[{},funProto,proto f.key f.accessor,ctor,method,method,buffer (some 0) locales,
    buffer (some 0) items,{},{}],()⟩
def direct (f : Family) (items : List Value) := Subclass.created (realm f items) 2
def atClass (f : Family) (items : List Value) : Temporal.World Unit :=
  ⟨((direct f items).allocate method).2,fun _ => none,0⟩
def formation (f : Family) (items : List Value) := grow (atClass f items) 3 2
def derived (f : Family) (items : List Value) := Subclass.created (formation f items).heap 12
def arrays (f : Family) (items : List Value) := ((derived f items).allocate method).2

def opts (args : List Value) := args.tail.head?.getD Value.undef

structure Setup (f : Family) (items : List Value) : Prop where
  playlist : (realm f items).node 6 = some (buffer (some 0) locales)
  first : Uses f.service (realm f items) 3 2 [.object 6]
  choose : ClassDefinition.select (inherit 3 1) (atClass f items).heap (.object 3) =
    some (.normal ⟨3,some 2⟩,(atClass f items).heap)
  subclass : Class (atClass f items) 3 2 13 12 (formation f items)
  superCall : Uses f.service (formation f items).heap 13 12 [.object 6,.undef]
  sameOptions : opts [.object 6] = opts [.object 6,.undef]
  data : (arrays f items).node 7 = some (buffer (some 0) items)
  methods : (arrays f items).node 11 = some method ∧ (arrays f items).node 15 = some method

theorem setup (f : Family) (items : List Value) : Setup f items := by
  have read : Get plain (atClass f items).heap 3 protoKey (.object 3) 1
      (.normal (.object 2),(atClass f items).heap) :=
    ⟨_,.own (o:=ctor) rfl (Object.own_put _ _ _),.data⟩
  obtain ⟨_,_,_,prev⟩ := Temporal.World.push_state (atClass f items) (prototypeObject 2 13) none
  obtain ⟨_,_,_,next⟩ := Temporal.World.push_state
    ((atClass f items).push (prototypeObject 2 13) none) (classObject 3 12) none
  exact ⟨rfl,uses _ _ ⟨_,.own (o:=ctor) rfl (Object.own_put _ _ _),.data⟩,
    selected _ read,⟨rfl,rfl,by decide,rfl,rfl,rfl,Temporal.World.append prev next⟩,
    uses _ _ ⟨_,.own (o:=classObject 3 12) rfl (Object.own_put _ _ _),.data⟩,rfl,rfl,rfl,rfl⟩

end JsProof.Objects.Intl.SubclassMethod
