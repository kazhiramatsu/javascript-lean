import Test262ClassArraySyntax

/-!
Array construction in a pristine realm extended with the push builtin.
The class has no other methods. The same newTarget supplies the prototype
in explicit and default super calls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassArray
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put Brand)
open AssignmentProperty (Layout)
open CompoundAccess (plain)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Assign (indexKey lengthKey)

def pushId : ObjectId := ObjectBox.initial.nodes.length

def realm : World :=
  let h := (ObjectBox.initial.allocate (ObjectBox.functionObject 1)).2
  let p := (ObjectBox.prototype .array).put (key "push") (.data (.object pushId) true false true)
  h.setNode Brand.array.prototype p

def prepare (name : String) : Option (Layout × World) := do
  let (parent,h) ← ClassBuild.extendsParent realm Brand.array.ctor
  ClassBuild.build h name parent

def Prepared (name : String) (cls : Layout) (h : World) :=
  ∃ parent t, ClassDefinition.Selected (ClassBuild.base Brand.array.ctor) realm
    (.object Brand.array.ctor) (.normal parent,t) ∧ ClassBuild.build t name parent = some (cls,h)

def Form.mode (args : List V) : Form → ClassDefault.Forward
  | .implicit => .default
  | .single => .first
  | .two => .literal [ClassDefault.argument args,ClassDefault.argument args.tail]

def Form.project (args : List V) : Form → List V
  | .implicit => args
  | .single => [ClassDefault.argument args]
  | .two => [ClassDefault.argument args,ClassDefault.argument args.tail]

def register (h : World) (i : ObjectId) : World :=
  {h with extra := {h.extra with arrays := i::h.extra.arrays}}

def construct : ClassDefault.Build := fun h args target => do
  let (.normal (.object proto),t) ← Objects.get plain.calls h target (key "prototype")
    (.object target) h.nodes.length | none
  let o ← Arrays.construct (some proto) args
  let (id,u) := t.allocate o
  return (id,register u id)

def Constructed (h : World) (args : List V) (target id : ObjectId) (u : World) :=
  ∃ proto t o w, Get plain.calls h target (key "prototype") (.object target) h.nodes.length
      (.normal (.object proto),t) ∧ Arrays.Constructs (some proto) args (some o) ∧
    t.allocate o = (id,w) ∧ u = register w id

def create (cls : Layout) (f : Form) (h : World) (x : String) (args : List V) : Option World := do
  let (i,t) ← ClassDefault.derived cls.ctor Brand.array.ctor construct (f.mode args)
    h args cls.ctor
  return put t x (.object i)

def Created (cls : Layout) (f : Form) (h : World) (x : String) (args : List V) (z : World) :=
  ClassDefault.parent cls.ctor h = (.ok Brand.array.ctor,h) ∧
    ∃ id t, Constructed h (f.project args) cls.ctor id t ∧ z = put t x (.object id)

variable {cls : Layout} {f : Form} {args : List V} {h z : World}
  {x : String} {id target : ObjectId}

theorem prepared_iff : prepare x = some (cls,h) ↔ Prepared x cls h := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,base,made⟩ := unpack ok
    exact ⟨_,_,ClassBuild.extends_iff.mp base,made⟩
  · rintro ⟨_,_,base,made⟩
    exact repack (ClassBuild.extends_iff.mpr base) made

theorem forwarded (args : List V) (f : Form) :
    (f.mode args).project args = some (f.project args) := by cases f <;> rfl

theorem construct_iff : construct h args target = some (id,z) ↔ Constructed h args target id z := by
  constructor
  · intro ok
    obtain ⟨⟨c,_⟩,read,ok⟩ := unpack ok
    cases c with
    | normal proto =>
      cases proto with
      | object _ =>
        obtain ⟨_,built,done⟩ := unpack ok
        cases done
        exact ⟨_,_,_,_,get_iff.mpr read,Arrays.construct_iff.mp built,rfl,rfl⟩
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨_,_,_,_,read,built,made,rfl⟩
    cases made
    exact repack (get_iff.mp read) (repack built.run rfl)

theorem create_iff :
    create cls f h x args = some z ↔ Created cls f h x args z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,made,done⟩ := unpack ok
    obtain ⟨base,_,sent,built⟩ := ClassDefault.delivered_iff.mp made
    rw [forwarded] at sent
    cases sent
    cases done
    exact ⟨base,_,_,construct_iff.mp built,rfl⟩
  · rintro ⟨base,_,_,built,rfl⟩
    exact repack (ClassDefault.delivered_iff.mpr
      ⟨base,_,forwarded args f,construct_iff.mpr built⟩) rfl

theorem Constructed.shape (made : Constructed h args target id z) :
    ∃ proto t o, Get plain.calls h target (key "prototype") (.object target) h.nodes.length
      (.normal (.object proto),t) ∧ t.node id = none ∧ z.node id = some o ∧
      o.prototype = some proto ∧
      ((¬ Arrays.numeric args ∧ Arrays.lengthOf o = some (args.length,true)) ∨
       ∃ n m, args = [.primitive (.number n)] ∧ Arrays.asLength n = some m ∧
         Arrays.lengthOf o = some (m,true) ∧ ∀ k, k ≠ lengthKey → o.own k = none) := by
  obtain ⟨_,t,o,_,read,constructed,allocated,rfl⟩ := made
  cases allocated
  exact ⟨_,_,_,read,t.allocate_fresh o,t.node_allocate o,Arrays.construct_length constructed.run⟩
end JsProof.Test262.ClassArray
