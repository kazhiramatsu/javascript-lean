import FlowClassLinearScope
import FlowClassCopyContrast

/-! A non-vacuous instance of the separation theorem. The auxiliary bit
    records an externally visible write performed by the throwing setter.
    Both complete traces have exactly the same three source observations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PropertyTransfer.Witness
open Objects (Heap Key Object Descriptor)
open Linear (machine)

def key : Key := .string [120]
def target : Object := {properties := [(key,.accessor none (some 2) false true)]}
def source (v : Objects.Value) : Object := {properties := [(key,.fresh v)]}
def initial (v : Objects.Value) : Heap Bool := ⟨[target,source v,{}],false⟩

def setter (err : Objects.Value) : Objects.Calls Bool := fun id self args h =>
  match id,self,args with
  | 2,.object 0,[_] => (.throwValue err,{h with extra := true})
  | _,_,_ => (.typeError,h)

def fire (err : Objects.Value) : OrdinaryAccess.Dispatcher Bool Empty Empty :=
  fun id self args => Linear.emit (setter err id self args)

theorem calls (err : Objects.Value) :
    OrdinaryAccess.Dispatches machine (fire err) (setter err) := by
  intro id self args h out t
  rw [Linear.runs_iff]
  rfl

def observed (v : Objects.Value) (result : Objects.Completion Bool) :=
  Objects.Assign.Event.keys 1 (.normal [key]) :: events 1 0 key (.fresh v) v result

theorem separates (v err : Objects.Value) :
    Execution (assignment (fire err) Objects.Assign.noBox) (initial v)
      (Objects.Assign.program (.object 0) [.object 1])
      ⟨.throwValue err,{initial v with extra := true},observed v (.throwValue err)⟩ ∧
    Execution (creating (assignment (fire err) Objects.Assign.noBox)) (initial v)
      (Objects.Copy.program 0 (.object 1) [])
      ⟨.normal (),⟨[source v,source v,{}],false⟩,observed v (.normal true)⟩ :=
  setter_difference (h := initial v) (i := 0) (j := 1) (k := key)
    (source := source v) (target := target) (d := .fresh v)
    (u := initial v) (t := {initial v with extra := true})
    (v := v) (err := err) (getter := none) (setter := 2) (enumerable := false)
    (calls err) rfl rfl rfl rfl (Objects.get_iff.mpr rfl) rfl rfl rfl

end JsProof.Flow.PropertyTransfer.Witness
