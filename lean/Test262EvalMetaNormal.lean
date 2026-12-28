import Test262EvalMetaRun

/-!
Call and Construct have different new.target values even though both run the same eval text. Re-reading a method's home object after SetPrototypeOf must observe the new parent rather than the receiver's own property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalMeta
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)

def ordinaryCall (caller : Bool) (text : Text) (target : V) (h : Heap) :
    Option (Objects.Outcome Memory V) := do
  let (.normal v,t) ← run ⟨.ordinary target,0⟩ caller ⟨true,text⟩ h | none
  pure (.normal .undef,save t v)

def constructor (caller : Bool) (text : Text) : FunctionNew.Base.Body Memory :=
  fun _ => ordinaryCall caller text (.object targetId)

def construct (caller : Bool) (text : Text) (h : Heap) :=
  FunctionNew.Base.construct unexpected (constructor caller text) 0 targetId h.nodes.length h

theorem ordinaryCall_target {text} (parsed : inner text = some .target) (caller target h) :
    ordinaryCall caller text target h = some (.normal .undef,save h target) :=
  repack (run_iff.mpr (arrow_target parsed caller 0 target h)) rfl

theorem construct_target {text} (parsed : inner text = some .target)
    {h : Heap} {p : V} {t : Heap} (caller)
    (read : Objects.Get unexpected h targetId (key "prototype") (.object targetId)
      h.nodes.length (.normal p,t)) :
    let (i,s) := t.allocate (FunctionNew.Base.fresh 0 p)
    FunctionNew.Base.Constructed unexpected (constructor caller text) 0 targetId h.nodes.length
      h (.normal (.object i),save s (.object targetId)) ∧
    t.node i = none ∧ s.node i = some (FunctionNew.Base.fresh 0 p) := by
  refine ⟨FunctionNew.Base.returned_primitive read rfl
    (ordinaryCall_target parsed caller (.object targetId) _),
    Objects.Heap.allocate_fresh t (FunctionNew.Base.fresh 0 p),
    Objects.Heap.node_allocate t (FunctionNew.Base.fresh 0 p)⟩

def afterCall := save initial .undef
def allocated := afterCall.allocate (FunctionNew.Base.fresh 0 (.object 5))

theorem target_pair {text} (parsed : inner text = some .target) (caller) :
    ordinaryCall caller text .undef initial = some (.normal .undef,afterCall) ∧
    construct caller text afterCall = some (.normal (.object allocated.1),
      save allocated.2 (.object targetId)) ∧
    afterCall.extra.assigned = .undef ∧ allocated.1 ≠ targetId ∧
    afterCall.node allocated.1 = none ∧ allocated.2.node allocated.1 = some {prototype := some 5} := by
  have read : Objects.Get unexpected afterCall targetId (key "prototype") (.object targetId)
      afterCall.nodes.length (.normal (.object 5),afterCall) := Objects.get_iff.mpr rfl
  obtain ⟨entered,fresh,receiver⟩ := construct_target parsed caller read
  exact ⟨ordinaryCall_target parsed caller .undef _,FunctionNew.Base.construct_iff.mpr entered,
    rfl,by decide,fresh,receiver⟩

def methodSite : SiteInfo := ⟨.method homeId (.object homeId),0⟩

def methodCall (caller : Bool) (text : Text) (h : Heap) : Option Heap := do
  let (.normal (.object i),t) ← Objects.get unexpected h homeId (key "method") (.object homeId)
    h.nodes.length | none
  guard (i = methodId)
  let (.normal v,u) ← run methodSite caller ⟨true,text⟩ t | none
  pure (save u v)

def parent (n : Nat) : Object :=
  {prototype := some 0,properties := [(key "test262",.fresh (num n))]}

def another (n : Nat) := afterCall.allocate (parent n)

def retarget (n : Nat) := Objects.Prototypes.replace (another n).2 homeId home (some (another n).1)

theorem changed (n) :
    Objects.Prototypes.set (another n).2 homeId (some (another n).1) =
      some (.normal true,retarget n) ∧
    (retarget n).node homeId = some {home with prototype := some (another n).1} ∧
    (retarget n).node (another n).1 = some (parent n) :=
  ⟨rfl,rfl,rfl⟩

theorem method_read {text name} (parsed : inner text = some (.property name))
    {caller h v t} (read : PropertyRead methodSite.frame name h (.normal v) t) :
    Runs methodSite caller ⟨true,text⟩ h (.normal v) t :=
  clean (out := .normal v) parsed rfl (repack (x := ()) rfl (property_iff.mpr read))

theorem super_pair {text} (parsed : inner text = some (.property (ascii "test262")))
    (caller n) :
    methodCall caller text initial = some afterCall ∧
    Objects.Prototypes.Modified (another n).2 homeId (some (another n).1)
      (.normal true,retarget n) ∧
    methodCall caller text (retarget n) = some (save (retarget n) (num n)) ∧
    home.own (key "test262") = some (.fresh (.primitive .null)) := by
  have first : PropertyRead methodSite.frame (ascii "test262") initial (.normal .undef) initial :=
    property_iff.mp rfl
  have second : PropertyRead methodSite.frame (ascii "test262") (retarget n)
      (.normal (num n)) (retarget n) := property_iff.mp rfl
  refine ⟨?_,Objects.Prototypes.set_sound (changed n).1,?_,rfl⟩
  · exact repack (x := (.normal (.object methodId),initial)) rfl
      (repack (x := ()) rfl (repack (run_iff.mpr (method_read parsed first)) rfl))
  · exact repack (x := (.normal (.object methodId),retarget n)) rfl
      (repack (x := ()) rfl (repack (run_iff.mpr (method_read parsed second)) rfl))

end JsProof.Test262.EvalMeta
