import Test262RelationBrandSlots

/-!
Classes.declare and Classes.construct perform object layout, slot installation and field initialization. Their method records are used for allocation, owner and dispatch identity only. Gate supplies the actual membership body. The private methods and getters are never invoked. A call to their code in this projection is rejected. A lexical class expression inside Parent.init creates its own scope, without an extends clause.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationBrand
open Values (Text Datum Number)
open Objects
open Classes (Address Slot Store)
open Classes.PrivateScope (Scope Binding Resolves resolve)

def deny : Classes.Apply := fun _ _ _ _ => none

def hidden : Kind → Classes.Member
  | .field => .field ⟨"field",true,.value (.literal .undef)⟩
  | .accessor => .method "accessor" .getter {}
  | .method => .method "method" .hidden {}

def decl (name : String) (k : Kind) (entry : String) (generator : Bool) : Classes.ClassDecl :=
  let member := if generator then Classes.Member.generator entry ⟨[],{}⟩ else .method entry .ordinary {}
  ⟨name,none,[⟨false,hidden k⟩,⟨true,member⟩]⟩

def owner (h : Store) (fn : ObjectId) (generator : Bool) : Option ObjectId :=
  if generator then (Classes.lookup fn h.extra.generators).map Prod.fst
  else (Classes.lookup fn h.extra.functions).map Classes.Code.owner

def install (h : Store) (name : String) (k : Kind) (entry : String) (generator : Bool) :
    Option (ObjectId × Store) := do
  let (.normal (),s) ← Classes.declare deny h (decl name k entry generator) | none
  let c ← Classes.lookup name s.extra.classes
  let fn ← Classes.publicMethod s c.ctor entry
  let id ← owner s fn generator
  guard (id = c.ctor)
  pure (id,s)

def Installed (h : Store) (name : String) (k : Kind) (entry : String) (generator : Bool)
    (id : ObjectId) (s : Store) :=
  ∃ c fn, Classes.declare deny h (decl name k entry generator) = some (.normal (),s) ∧
    Classes.lookup name s.extra.classes = some c ∧
    Classes.publicMethod s c.ctor entry = some fn ∧ owner s fn generator = some id ∧ id = c.ctor

theorem install_iff {h name k entry gen id s} : install h name k entry gen = some (id,s) ↔
    Installed h name k entry gen id s := by
  constructor
  · intro ok
    obtain ⟨⟨r,t⟩,made,tail⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | normal x =>
      cases x
      obtain ⟨c,bound,tail⟩ := Assign.bind_some_iff.mp tail
      obtain ⟨fn,found,tail⟩ := Assign.bind_some_iff.mp tail
      obtain ⟨o,ownerId,tail⟩ := Assign.bind_some_iff.mp tail
      by_cases equal : o = c.ctor
      · simp only [guard,ite_eq_left equal,Option.bind_eq_bind,Option.bind_some,pure] at tail
        cases tail
        exact ⟨c,fn,made,bound,found,ownerId,equal⟩
      · simp only [guard,ite_eq_right equal,Option.bind_eq_bind,Option.bind_none,failure] at tail
        cases tail
    | _ => cases tail
  · rintro ⟨c,fn,made,bound,found,ownerId,equal⟩
    refine Assign.bind_some_iff.mpr ⟨_,made,Assign.bind_some_iff.mpr ⟨_,bound,
      Assign.bind_some_iff.mpr ⟨_,found,Assign.bind_some_iff.mpr ⟨_,ownerId,?_⟩⟩⟩⟩
    simp only [guard,ite_eq_left equal,Option.bind_eq_bind,Option.bind_some,pure]

def beginClass (name : String) (kind : Kind) (gen : Bool) : Option (Gate × Store) := do
  let (id,h) ← install Classes.empty name kind "isNameIn" gen
  pure (.hidden kind [frame kind id],h)

def nested (kind : Kind) : Option (Gate × Store) := do
  let (parent,h) ← install Classes.empty "Parent" kind "init" false
  let (child,t) ← install h "Child" kind "isNameIn" false
  guard (child ≠ parent)
  pure (.hidden kind [frame kind child,frame kind parent],t)

def setup : Form → Option (Gate × Store)
  | .direct k true => nested k
  | .direct k false => beginClass "Class" k false
  | .ordinaryAwait => beginClass "C" .field false
  | .iterator true => beginClass "C" .field true
  | .iterator false | .ordinaryYield => some (.ordinary,Classes.empty)

def literal (flag : Bool) : Object :=
  let properties := if flag then
      [(Key.string [],Descriptor.fresh (.primitive (.number Number.posZero)))]
    else []
  {properties}

def make (h : Store) : Source → Option (ObjectId × Store)
  | .literal b => some (h.allocate (literal b))
  | .instance name => do
    let (.normal id,s) ← Classes.construct deny h name | none
    pure (id,s)

def Made (h : Store) (source : Source) (id : ObjectId) (s : Store) : Prop :=
  match source with
  | .literal b => h.allocate (literal b) = (id,s)
  | .instance name => Classes.construct deny h name = some (.normal id,s)

theorem make_iff {h source id s} : make h source = some (id,s) ↔ Made h source id s := by
  cases source with
  | literal => exact Option.some.injEq _ _ |>.to_iff
  | «instance» name =>
    constructor
    · intro ok
      obtain ⟨⟨r,t⟩,made,result⟩ := Assign.bind_some_iff.mp ok
      cases r <;> cases result
      exact made
    · intro made
      exact Assign.bind_some_iff.mpr ⟨_,made,rfl⟩

theorem identified {k : Kind} {gate : Gate} {s : Store} (ok : nested k = some (gate,s)) :
    ∃ p c h, Installed Classes.empty "Parent" k "init" false p h ∧
      Installed h "Child" k "isNameIn" false c s ∧
      c ≠ p ∧ gate = .hidden k [frame k c,frame k p] := by
  obtain ⟨⟨p,h⟩,outer,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨c,t⟩,inner,eq⟩ := Assign.bind_some_iff.mp rest
  by_cases distinct : c ≠ p
  · simp only [guard,ite_eq_left distinct,Option.bind_eq_bind,Option.bind_some,pure] at eq
    cases eq
    exact ⟨p,c,h,install_iff.mp outer,install_iff.mp inner,distinct,rfl⟩
  · simp only [guard,ite_eq_right distinct,Option.bind_eq_bind,Option.bind_none,failure] at eq
    cases eq

end JsProof.Test262.RelationBrand
