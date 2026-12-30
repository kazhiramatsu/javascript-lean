import Test262TargetSuperClass
import ObjectDefineOwn

/-!
The arrow observes a shared derived this cell. Before SuperCall and in the parent constructor it throws a ReferenceError. The post-bind field writes the initializer receiver, then the captured receiver, then defines an own data property with that same value. An unsupported runner state is kept separate from an abrupt completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DerivedThis
open JsProof.Objects
open GeneratorMeta (V key num)
open FunctionNew (Store deny)
open TargetSuper (Why fresh origin Build)
open TopLevel (varProperty)
open CallTarget (global root initial read)

namespace Probe

def callback := key "probeCtorThis"
def fieldThis := key "thisDuringField"
def capturedThis := key "thisFromProbe"
def bodyThis := key "thisDuringCtor"
def cls := key "C"
def result := key "instance"
def fieldKey := key "field"
def names := [callback,fieldThis,capturedThis,bodyThis,cls,result]

def words : List Key → Object → Object
  | [],o => o
  | k::ks,o => words ks (o.put k (varProperty .undef))

def vars := words names root
def preparedBase := fresh origin "Base" 0 (initial.setNode global vars)
def prepared := fresh ⟨7,some 6⟩ "C" 0 preparedBase
def classGlobal := vars.put cls (varProperty (.object 9))
def declared := prepared.setNode global classGlobal
def arrow := GeneratorMeta.fn 1 "probeCtorThis" 0
def made := (declared.allocate arrow).2
def readyGlobal := classGlobal.put callback (varProperty (.object 10))
def ready := made.setNode global readyGlobal

def Introduced (strict : Bool) (h : Store) (o : Object) : List Key → Prop
  | [] => True
  | k::ks =>
    let t := o.put k (varProperty .undef)
    GlobalVar.Introduced global strict (h.setNode global o) k (h.setNode global t) ∧
      Introduced strict h t ks

def Prepared (strict : Bool) :=
  Introduced strict initial root names ∧ initial.setNode global root = initial ∧
  TargetSuper.extendsFrom preparedBase 7 6 ∧ TargetSuper.extendsFrom prepared 9 8 ∧
  GlobalVar.Placed global deny strict prepared cls (.object 9) declared ∧
  declared.node 10 = none ∧ made.node 10 = some arrow ∧
  GlobalVar.Placed global deny true made callback (.object 10) ready ∧
  ∃ e, TargetSuper.lexically strict vars [("Base",7)] = some e ∧
    e.read (.script strict) (key "Base") = some (.object 7) ∧ vars.own (key "Base") = none

theorem layout (strict : Bool) : Prepared strict :=
  ⟨⟨GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,
    GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,trivial⟩,
    rfl,TargetSuper.heritage rfl,TargetSuper.heritage rfl,GlobalVar.placed _ rfl _,
    rfl,rfl,GlobalVar.placed _ rfl _,_,rfl,rfl,rfl⟩

/-- The arrow skips its own lexical this. It reads the derived frame,
even when invoked from a base constructor or a field initializer with another active frame. -/
def capture (h : Store) (slot : Option ObjectId) : Option (Except Why ObjectId) := do
  let (.normal (.object id),_) ← Objects.get deny h global callback (.object global) 1 | none
  guard (id = 10)
  pure (TargetSuper.value ⟨h,slot⟩).1

theorem capture_iff (hit : read h callback (.object 10)) (slot : Option ObjectId) :
    capture h slot = some (match slot with
      | none => .error .uninitialized
      | some i => .ok i) := by
  unfold capture
  rw [get_iff.mp hit]
  cases slot <;> rfl

def before (h : Store) (slot : Option ObjectId) : Option Unit := do
  let .error .uninitialized ← capture h slot | none
  pure ()

def body (slot : Option ObjectId) : FunctionNew.Base.Body Unit := fun _ h => do
  before h slot
  pure (.normal .undef,h)

def build (slot : Option ObjectId) : Build := fun h _ _ n => do
  let (.normal (.object id),u) ← FunctionNew.Base.construct deny (body slot) 0 n h.nodes.length h | none
  pure (id,u)

def fields (v : V) := Properties.Fields.full (.fresh v)

def initField (s : TargetSuper.State) (i : ObjectId) : Option Store := do
  let h ← GlobalVar.place global s.heap fieldThis (.object i)
  let .ok j ← capture h s.bound | none
  let t ← GlobalVar.place global h capturedThis (.object j)
  let o ← t.node i
  let obj ← Properties.define o fieldKey (fields (.object j))
  pure (t.setNode i obj)

def elements (s : TargetSuper.State) (v : ObjectId) : TargetSuper.Reply Unit :=
  match initField s v with
  | none => (.error .outside,s)
  | some h => (.ok (),{s with heap := h})

def ops (slot : Option ObjectId) :=
  {TargetSuper.ops 9 7 (TargetSuper.args []) (build slot) with elements := elements}

def allocated := (ready.allocate (FunctionNew.Base.fresh 0 (.object 8))).2
def self := Objects.Value.object 11
def fieldGlobal := readyGlobal.put fieldThis (varProperty self)
def fieldStarted := allocated.setNode global fieldGlobal
def probeGlobal := fieldGlobal.put capturedThis (varProperty self)
def probed := fieldStarted.setNode global probeGlobal
def instanceObject := (FunctionNew.Base.fresh 0 (.object 8)).put fieldKey (.fresh self)
def initialized := probed.setNode 11 instanceObject
def bodyGlobal := probeGlobal.put bodyThis (varProperty self)
def afterBody := initialized.setNode global bodyGlobal
def finalState := afterBody.setNode global (bodyGlobal.put result (varProperty self))

def Observed (strict : Bool) :=
  Prepared strict ∧
  before ready none = some () ∧ before allocated none = some () ∧
  FunctionNew.Base.Constructed deny (body none) 0 9 ready.nodes.length ready (.normal self,allocated) ∧
  initField ⟨allocated,none⟩ 11 = none ∧
  GlobalVar.Placed global deny true allocated fieldThis self fieldStarted ∧
  capture fieldStarted (some 11) = some (.ok 11) ∧
  GlobalVar.Placed global deny true fieldStarted capturedThis self probed ∧
  Properties.Applied (FunctionNew.Base.fresh 0 (.object 8)) fieldKey (fields self) instanceObject ∧
  SuperCall.Evaluates (ops none) 9 ⟨ready,none⟩ (.normal 11,⟨initialized,some 11⟩) ∧
  TargetSuper.value ⟨initialized,some 11⟩ = (.ok 11,⟨initialized,some 11⟩) ∧
  GlobalVar.Placed global deny true initialized bodyThis self afterBody ∧
  GlobalVar.Placed global deny strict afterBody result self finalState ∧
  read finalState fieldThis self ∧ read finalState capturedThis self ∧
  read finalState bodyThis self ∧ read finalState result self ∧
  Get deny finalState 11 fieldKey self 1 (.normal self,finalState)

theorem observed (strict : Bool) : Observed strict :=
  ⟨layout _,rfl,rfl,FunctionNew.Base.construct_iff.mp rfl,rfl,
    GlobalVar.placed _ rfl _,rfl,GlobalVar.placed _ rfl _,Properties.define_iff.mp rfl,
    SuperCall.run_iff.mp rfl,rfl,GlobalVar.placed _ rfl _,GlobalVar.placed _ rfl _,
    get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl⟩

end Probe

end JsProof.Test262.DerivedThis
