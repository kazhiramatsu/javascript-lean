import Test262DerivedReturnBase

/-!
Source-level var cells, constructor objects and property reads for the first two calls. The failed write precedes super. A precise negative second operand flows through the parent's returned object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DerivedReturn
open JsProof.Objects
open GeneratorMeta (V key num)
open FunctionNew (Store deny)
open TargetSuper (Why fresh origin Build)
open TopLevel (varProperty)
open CallTarget (global root initial read)
open JsProof.Values (Number)
open GeneratorMeta (flag hidden fn)
open TargetSuper (build args Ran value)
open FunctionNew (noop)

def b := key "b"
def s := key "s"
def s2 := key "s2"
def s3 := key "s3"

def begin : Store :=
  let o := FunctionNew.root.put ownKey (.data (.object 6) true false true)
  let c := FunctionNew.functionParent.put callKey (.data (.object 7) true false true)
  let h := (initial.setNode 0 o).setNode 1 c
  let h := (h.allocate (fn 1 "hasOwnProperty" 1)).2
  (h.allocate (fn 1 "call" 1)).2

def first := root.put b (varProperty .undef)
def second := first.put s (varProperty .undef)
def third := second.put s2 (varProperty .undef)
def reserved := third.put s3 (varProperty .undef)
def defined := begin.setNode global reserved
def base := fresh origin "Base" 2 defined
def sub := fresh ⟨9,some 8⟩ "Subclass" 2 base
def h1 := after p12 sub 8
def root1 := reserved.put b (varProperty (.object 13))
def h2 := h1.setNode global root1
def h3 := after p2m h2 10
def root2 := root1.put s (varProperty (.object 15))
def h4 := h3.setNode global root2
def sub2 := fresh ⟨9,some 8⟩ "Subclass2" 1 h4

def Setup (strict : Bool) :=
  GlobalVar.Introduced global strict begin b (begin.setNode global first) ∧
  GlobalVar.Introduced global strict (begin.setNode global first) s (begin.setNode global second) ∧
  GlobalVar.Introduced global strict (begin.setNode global second) s2 (begin.setNode global third) ∧
  GlobalVar.Introduced global strict (begin.setNode global third) s3 defined ∧
  TargetSuper.extendsFrom base 9 8 ∧ TargetSuper.extendsFrom sub 11 10 ∧
  TargetSuper.extendsFrom sub2 17 16

theorem setup (strict : Bool) : Setup strict :=
  ⟨GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,
    GlobalVar.introduced rfl _,TargetSuper.heritage rfl,TargetSuper.heritage rfl,
    TargetSuper.heritage rfl⟩

def Seen (h : Store) (i : ObjectId) (p : Pair) :=
  h.node i = some (make p) ∧
  Get deny h i property (.object i) 1 (.normal p.sum,h) ∧
  Get deny h i absent (.object i) 2 (.normal .undef,h) ∧
  Get deny h i ownKey (.object i) 2 (.normal (.object 6),h) ∧
  (make p).own absent = none

def Direct (strict : Bool) :=
  Replaced p12 sub 9 8 h1 ∧
  GlobalVar.Placed global deny strict h1 b (.object 13) h2 ∧
  read h2 b (.object 13) ∧ Get deny h2 13 property (.object 13) 1 (.normal (num 3),h2)

theorem direct (strict : Bool) : Direct strict :=
  ⟨⟨precise.1,get_iff.mpr rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,rfl,rfl,rfl,
    get_iff.mpr rfl⟩,GlobalVar.placed _ rfl _,get_iff.mpr rfl,get_iff.mpr rfl⟩

def tryAssignment (s : TargetSuper.State) : TargetSuper.Reply Unit :=
  match value s with
  | (.error e,t) => (.error e,t)
  | (.ok i,t) =>
    match Objects.set deny t.heap i absent (num 3) (.object i) t.heap.nodes.length with
    | some (.normal true,u) => (.ok (),{t with heap := u})
    | _ => (.error .outside,t)

theorem no_put (h : Store) :
    tryAssignment ⟨h,none⟩ = (.error .uninitialized,⟨h,none⟩) := rfl

def Subclass (strict : Bool) :=
  tryAssignment ⟨h2,none⟩ = (.error .uninitialized,⟨h2,none⟩) ∧
  Replaced p2m h2 11 10 h3 ∧
  Ran 11 9 (args p2m.args) (invoke p2m) 11 ⟨h2,none⟩ (.normal 15,⟨h3,some 15⟩) ∧
  Seen h3 15 p2m ∧
  value ⟨h3,some 15⟩ = (.ok 15,⟨h3,some 15⟩) ∧
  GlobalVar.Placed global deny strict h3 s (.object 15) h4 ∧
  read h4 s (.object 15) ∧ Seen h4 15 p2m ∧ p2m.sum = num 1

theorem subclass (strict : Bool) : Subclass strict :=
  ⟨no_put _,⟨precise.2.1,get_iff.mpr rfl,FunctionNew.Base.construct_iff.mp rfl,
    rfl,rfl,rfl,rfl,get_iff.mpr rfl⟩,
    SuperCall.run_iff.mp rfl,⟨rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩,rfl,
    GlobalVar.placed _ rfl _,get_iff.mpr rfl,
    ⟨rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩,rfl⟩

end JsProof.Test262.DerivedReturn
