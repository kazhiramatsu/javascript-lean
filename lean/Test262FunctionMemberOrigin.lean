import Test262FunctionStorage
import Test262FunctionMetadataCreate

/-! Specialize FunctionMetadata.installed to a plain or generator
method with a constant key. It installs the freshly allocated function
identity on the selected side of the class or object. An async body
has the same observable name and arity slots. No body is invoked here. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FunctionMetadata
open Objects

def blank : State := {h:={nodes:=[{}],extra:={}}}
def projected (s : State) : Heap Unit := ⟨s.h.nodes,()⟩

def member (isStatic : Bool) (role : Role) (display : Values.Text)
    (f : FunctionValue) : Member := ⟨isStatic,role,.text display,f⟩

structure Installation (s : State) (hosts : Hosts) (isStatic : Bool)
    (role : Role) (display : Values.Text) (f : FunctionValue)
    (target : ObjectId) (t : State) : Prop where
  selected : hosts.select isStatic = some target
  transition : (member isStatic role display f).install hosts s = some t
  fresh : s.h.node s.h.nodes.length = none
  origin : instantiate s f display role = some (f.allocate s display role)
  installed : ∃ o, t.h.node target = some o ∧
    o.own (.string display) = some (role.slot s.h.nodes.length hosts.ctor.isNone)

theorem installed_member {s t : State} {hosts : Hosts} {isStatic : Bool}
    {role : Role} {display : Values.Text} {f : FunctionValue} {target : ObjectId}
    (site : hosts.select isStatic = some target) (simple : (f.kind == Kind.classValue) = false)
    (ok : (member isStatic role display f).install hosts s = some t) :
    Installation s hosts isStatic role display f target t := by
  have create : instantiate s f display role = some (f.allocate s display role) := by
    simp only [instantiate,simple,Bool.false_eq_true,↓reduceIte,Option.pure_def]
  obtain ⟨j,x,i,state,_,obj,side,path,allocated,_,node,hit⟩ := installed ok
  change hosts.select isStatic = some j at side
  rw [site] at side
  cases side
  change some (Resolved.mk (.string display) display) = some x at path
  cases path
  change instantiate s f display role = some (i,state) at allocated
  rw [create] at allocated
  cases allocated
  exact ⟨site,ok,s.h.allocate_fresh {},create,obj,node,hit⟩

end JsProof.Test262.FunctionMetadata
