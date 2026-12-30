import Test262DerivedReturnWorld
import NumberOrder

/-!
The local function writes called during argument evaluation. The already-bound receiver survives a second successful Base construction with a new replacement object. A separate negative input returns early and performs neither of those operations.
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

def h5 := after p12 sub2 16
def h6 := after p34 h5 16
def root3 := root2.put s2 (varProperty (.object 19))
def h7 := h6.setNode global root3
def h8 := after p12 h7 16
def root4 := root3.put s3 (varProperty (.object 23))
def h9 := h8.setNode global root4

def called := key "called"
/-- Only declarative cells are used in this view of the local var environment. -/
def cell (v : V) (e : TopLevel.Env) := e.push called ⟨some v,true⟩
def reservedLocal := cell .undef ⟨{},[]⟩
def localFalse := cell (flag false) reservedLocal
def localTrue := cell (flag true) localFalse

def tmp (e : TopLevel.Env) : Option (V × TopLevel.Env) := do
  let t ← e.assign (.script true) called (flag true)
  pure (num 3,t)

def actuals (e : TopLevel.Env) : Option (List V × TopLevel.Env) := do
  let (n,t) ← tmp e
  pure ([n,num 4],t)

def callArgs (s : TargetSuper.State) : TargetSuper.Reply (List V) :=
  match actuals localFalse with
  | some (xs,_) => (.ok xs,s)
  | none => (.error .outside,s)

def Branch :=
  reservedLocal.assign (.script true) called (flag false) = some localFalse ∧
  localFalse.read (.script true) called = some (flag false) ∧
  tmp localFalse = some (num 3,localTrue) ∧
  actuals localFalse = some (p34.args,localTrue) ∧
  localTrue.read (.script true) called = some (flag true)

theorem branch : Branch := ⟨rfl,rfl,rfl,rfl,rfl⟩

def Negative (x : Int) := (Number.ofInt x).lt (.ofNat 0)

def Positive (strict : Bool) :=
  Replaced p12 sub2 17 16 h5 ∧
  Ran 17 9 (args p12.args) (invoke p12) 17 ⟨sub2,none⟩ (.normal 19,⟨h5,some 19⟩) ∧
  Negative 1 = false ∧ Branch ∧
  Replaced p34 h5 17 16 h6 ∧
  Ran 17 9 callArgs (invoke p34) 17 ⟨h5,some 19⟩ (.stopped .bindThis .duplicate,⟨h6,some 19⟩) ∧
  value ⟨h6,some 19⟩ = (.ok 19,⟨h6,some 19⟩) ∧
  Get deny h6 21 property (.object 21) 1 (.normal (num 7),h6) ∧
  GlobalVar.Placed global deny strict h6 s2 (.object 19) h7 ∧
  read h7 s2 (.object 19) ∧ Get deny h7 19 property (.object 19) 1 (.normal (num 3),h7)

theorem positive (strict : Bool) : Positive strict :=
  ⟨⟨precise.1,get_iff.mpr rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,rfl,rfl,rfl,get_iff.mpr rfl⟩,
    SuperCall.run_iff.mp rfl,rfl,branch,
    ⟨precise.2.2,get_iff.mpr rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,rfl,rfl,rfl,get_iff.mpr rfl⟩,
    TargetSuper.super_again (t:=⟨h5,some 19⟩) (xs:=p34.args) (self:=21) rfl rfl rfl rfl,
    rfl,get_iff.mpr rfl,GlobalVar.placed _ rfl _,get_iff.mpr rfl,get_iff.mpr rfl⟩

def Early (strict : Bool) :=
  Replaced p12 h7 17 16 h8 ∧
  Ran 17 9 (args p12.args) (invoke p12) 17 ⟨h7,none⟩ (.normal 23,⟨h8,some 23⟩) ∧
  Negative (-1) = true ∧
  value ⟨h8,some 23⟩ = (.ok 23,⟨h8,some 23⟩) ∧
  h8.nodes.length = 24 ∧
  GlobalVar.Placed global deny strict h8 s3 (.object 23) h9 ∧
  read h9 s3 (.object 23) ∧ Get deny h9 23 property (.object 23) 1 (.normal (num 3),h9)

theorem early (strict : Bool) : Early strict :=
  ⟨⟨precise.1,get_iff.mpr rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,rfl,rfl,rfl,get_iff.mpr rfl⟩,
    SuperCall.run_iff.mp rfl,rfl,rfl,rfl,GlobalVar.placed _ rfl _,get_iff.mpr rfl,get_iff.mpr rfl⟩

end JsProof.Test262.DerivedReturn
