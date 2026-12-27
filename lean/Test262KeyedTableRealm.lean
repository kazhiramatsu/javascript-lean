import Test262KeyedTableScript

/-!
The observable fragment of an ordinary Realm. Each intrinsic constructor
has a distinct prototype. Methods are data properties and size is a
getter. Public heap properties are independent of the internal table.
No assignment to any prototype is accepted by this reader.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedTable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open Keyed (Method)

def brands : List Brand := [.map,.set,.weakMap,.weakSet]

def ordinal : Brand → Nat
  | .map => 0 | .set => 1 | .weakMap => 2 | .weakSet => 3

def methods : List Method := [.add,.set,.get,.has,.delete,.clear,.size]

def index : Method → Nat
  | .add => 0 | .set => 1 | .get => 2 | .has => 3 | .delete => 4 | .clear => 5
  | .size => 6 | _ => 7

def arity : Method → Nat
  | .set => 2
  | .add | .get | .has | .delete => 1
  | _ => 0

def first := ObjectBox.initial.nodes.length
def ctor (b : Brand) : ObjectId := first + ordinal b
def proto (b : Brand) : ObjectId := first + 4 + ordinal b
def fn (b : Brand) (m : Method) : ObjectId := first + 8 + 7*ordinal b + index m
def callId : ObjectId := first + 8 + 4*7

def builtin (b : Brand) : Object :=
  (ObjectBox.functionObject 0).put (key "prototype") (.data (.object (proto b)) false false false)

def install (b : Brand) (o : Object) (m : Method) : Object :=
  if Method.supported b m then
    let d := if m = .size then Descriptor.accessor (some (fn b m)) none false true
      else .data (.object (fn b m)) true false true
    o.put (key m.label) d
  else o

def prototype (b : Brand) : Object :=
  let parent : Object := {prototype := some ObjectBox.Brand.ordinary.prototype}
  let base := parent.put (key "constructor") (.data (.object (ctor b)) true false true)
  methods.foldl (install b) base

def realm : World :=
  let nodes := ObjectBox.initial.nodes ++ brands.map builtin ++ brands.map prototype ++
    brands.flatMap (fun _ => methods.map fun m => ObjectBox.functionObject (arity m)) ++
    [ObjectBox.functionObject 1]
  let h : World := ⟨nodes,{}⟩
  let o := ObjectBox.prototype .function
  h.setNode ObjectBox.Brand.function.prototype
    (o.put (key "call") (.data (.object callId) true false true))

structure Table where
  kind : Brand
  entries : Keyed.Table
  deriving Repr, Lean.ToExpr

structure State where
  heap : World := realm
  cls : Option (Derived × Layout) := none
  tables : List (ObjectId × Table) := []
  symbols : Symbols.Pool := []
  consts : List String := []

def State.table (s : State) (id : ObjectId) : Option Table :=
  (s.tables.find? fun e => decide (e.1 = id)).map Prod.snd

def State.save (s : State) (id : ObjectId) (b : Brand) (xs : Keyed.Table) : State :=
  {s with tables := (id,⟨b,xs⟩)::s.tables}

def State.reg (s : State) (i : SymbolId) : Bool :=
  (Symbols.keyFor s.symbols i).isSome

def prepare : Option Derived → Option State
  | none => some {}
  | some d => do
    let (parent,t) ← ClassBuild.extendsParent realm (ctor d.kind)
    let (cls,h) ← ClassBuild.build t d.name parent
    return {heap := h,cls := some (d,cls)}

def Prepared (s : State) : Option Derived → Prop
  | none => s = {}
  | some d => ∃ parent t cls h, ClassDefinition.Selected (ClassBuild.base (ctor d.kind)) realm
      (.object (ctor d.kind)) (.normal parent,t) ∧
      ClassBuild.build t d.name parent = some (cls,h) ∧
      s = {heap := h,cls := some (d,cls)}

theorem prepare_iff {cls : Option Derived} {s : State} : prepare cls = some s ↔ Prepared s cls := by
  cases cls with
  | none => constructor <;> intro ok <;> cases ok <;> rfl
  | some d =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,selected,ok⟩ := unpack ok
      obtain ⟨⟨_,_⟩,built,done⟩ := unpack ok
      cases done
      exact ⟨_,_,_,_,ClassBuild.extends_iff.mp selected,built,rfl⟩
    · rintro ⟨_,_,_,_,selected,built,rfl⟩
      exact repack (ClassBuild.extends_iff.mpr selected) (repack built rfl)

theorem saved (s : State) (id : ObjectId) (b : Brand) (xs : Keyed.Table) :
    (s.save id b xs).table id = some ⟨b,xs⟩ := by
  unfold State.save State.table
  dsimp only
  rw [List.find?_cons]
  dsimp only
  rw [decide_eq_true (rfl : id = id)]
  rfl

theorem other_saved (s : State) (id j : ObjectId) (b : Brand) (xs : Keyed.Table)
    (other : id ≠ j) : (s.save id b xs).table j = s.table j := by
  unfold State.save State.table
  dsimp only
  rw [List.find?_cons]
  dsimp only
  rw [decide_eq_false other]
end JsProof.Test262.KeyedTable
