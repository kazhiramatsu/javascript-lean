import Test262ArrowCapture
import Test262ChainCallSuper
import Test262SuperCallsRun
import Test262SuperMethodScope

/-!
Declare A and B extends A, installing only the methods present in source.
Select the real superclass constructor and prototype. The projected class
objects and method descriptors are shared with the class-definition model.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowSuper
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open GeneratorMeta (fn flag)
open ObjectBox (World Brand put)
open AssignmentProperty (Layout)
open CompoundAccess (plain constant)
open SuperCalls (Why Plan Receipt)

inductive Form where
  | rebinding
  | inConstructor
  | inMethod
  | lexical
  deriving Repr, Lean.ToExpr

def Form.baseMethod : Form → Bool
  | .inConstructor | .inMethod => true
  | _ => false

def Form.childMethod : Form → Bool
  | .inMethod => true
  | _ => false

def arrow := fn Brand.function.prototype "" 1

def install (h : World) (home : ObjectId) (x : String) : Option (ObjectId × World) := do
  let (i,t) := h.allocate (fn Brand.function.prototype x 0)
  let (.normal (.object owner),u) ←
    Objects.ClassDefinition.install t home (key x) (Objects.ClassDefinition.method i) | none
  guard (owner = home)
  pure (i,u)

theorem installed {h home x i u} (ok : install h home x = some (i,u)) :
    ∃ t, h.allocate (fn Brand.function.prototype x 0) = (i,t) ∧
      Objects.ClassDefinition.Defined t home (key x) (Objects.ClassDefinition.method i) u ∧
      ∀ calls receiver, Objects.Get calls u home (key x) receiver 1
        (.normal (.object i),u) := by
  obtain ⟨⟨c,t⟩,made,after⟩ := unpack ok
  cases c with
  | normal v =>
    cases v with
    | object owner =>
      obtain ⟨_,g,done⟩ := unpack after
      have same : owner = home := allowed g
      cases same
      cases done
      have definition := Objects.ClassDefinition.install_iff.mp made
      exact ⟨_,rfl,definition,fun calls receiver => definition.get calls receiver 0⟩
    | _ => cases after
  | _ => cases after

def optional (h : World) (home : ObjectId) (x : String) (present : Bool) :
    Option (Option ObjectId × World) := do
  if present then
    let (i,t) ← install h home x
    pure (some i,t)
  else pure (none,h)

theorem optional_iff {h home x present i u} :
    optional h home x present = some (i,u) ↔
      match present,i with
      | true,some j => install h home x = some (j,u)
      | false,none => h = u
      | _,_ => False := by
  cases present with
  | false => cases i <;> simp only [optional,pure,reduceCtorEq,Option.some.injEq,
      Prod.mk.injEq,ite_false,true_and,false_and] <;> rfl
  | true =>
    constructor
    · intro ok
      obtain ⟨⟨j,t⟩,hit,out⟩ := unpack ok
      cases Option.some.inj out; exact hit
    · cases i with
      | none => intro bad; cases bad
      | some _ => intro ok; exact repack ok rfl

structure Classes where
  base : Layout
  child : Layout
  parentMethod : Option ObjectId
  childMethod : Option ObjectId

/-- The input identifier count maps to the ClassDefault.count local slot. -/
def start := put ObjectBox.initial "calls" (num 0)

def setup (f : Form) : Option (Classes × World) := do
  let (a,t) ← ClassDefault.newClass start "A" 0 none
  let (m,u) ← optional t a.prototype "increment" f.baseMethod
  let (b,v) ← ChainCall.makeChild u a
  let (n,w) ← optional v b.prototype "incrementer" f.childMethod
  pure (⟨a,b,m,n⟩,w)

def Built (f : Form) (g : Classes) (h : World) :=
  ∃ t u v,
    ClassDefault.newClass start "A" 0 none = some (g.base,t) ∧
    optional t g.base.prototype "increment" f.baseMethod = some (g.parentMethod,u) ∧
    ChainCall.Child u g.base g.child v ∧
    optional v g.child.prototype "incrementer" f.childMethod = some (g.childMethod,h)

theorem setup_iff {f g h} : setup f = some (g,h) ↔ Built f g h := by
  constructor
  · intro ok
    obtain ⟨⟨a,t⟩,first,ok⟩ := unpack ok
    obtain ⟨⟨m,u⟩,parent,ok⟩ := unpack ok
    obtain ⟨⟨b,v⟩,child,ok⟩ := unpack ok
    obtain ⟨⟨n,w⟩,last,out⟩ := unpack ok
    cases Option.some.inj out
    exact ⟨t,u,v,first,parent,ChainCall.child_iff.mp child,last⟩
  · rintro ⟨t,u,v,first,parent,child,last⟩
    exact repack first (repack parent (repack (ChainCall.child_iff.mpr child) (repack last rfl)))

end JsProof.Test262.ArrowSuper
