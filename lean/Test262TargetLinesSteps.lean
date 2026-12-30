import Test262CallTarget

/-!
Script declarations precede the function expression initializers. Each pair records an ordinary invocation and a construction on consecutive heaps. The reset occurs only after the first pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TargetLines
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken)
open FunctionNew (ordinary deny)
open TopLevel (varProperty)
open AsyncActivation (Receiver bindThis)
open FunctionDispatch (Request)
open CallTarget (slot global read save call body null initial Store)

def extend (o : Object) (name : String) (v : V) := o.put (key name) (varProperty v)
def vars (v : V) :=
  let a := extend (CallTarget.root.put slot (varProperty v)) "withSpaces" .undef
  let b := extend a "withLineBreaks" .undef
  let c := extend b "withSLDC" .undef
  extend c "withMLC" .undef

def start (v : V) := initial.setNode global (vars v)

def Reserved (strict : Bool) :=
  let h := initial.setNode global (CallTarget.root.put slot (varProperty .undef))
  GlobalVar.Introduced global strict initial slot h ∧
  ∃ a b c,
    GlobalVar.Introduced global strict h (key "withSpaces") a ∧
    GlobalVar.Introduced global strict a (key "withLineBreaks") b ∧
    GlobalVar.Introduced global strict b (key "withSLDC") c ∧
    GlobalVar.Introduced global strict c (key "withMLC") (start .undef) ∧
    GlobalVar.Placed global deny strict (start .undef) slot null (start null)

theorem reserved (strict : Bool) : Reserved strict :=
  ⟨GlobalVar.introduced rfl _,_,_,_,GlobalVar.introduced rfl _,
   GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,GlobalVar.introduced rfl _,
   GlobalVar.placed _ rfl _⟩

structure State where
  memory : Store
  owner : Object

def write (s : State) (o : Object) : State := ⟨s.memory.setNode global o,o⟩
def State.slotValue (s : State) (v : V) := write s (s.owner.put slot (varProperty v))
def first : State := ⟨start null,vars null⟩

def bound (s : State) (name : String) :=
  let (id,t) := ordinary s.memory name 0
  let o := extend s.owner name (.object id)
  write ⟨t,s.owner⟩ o

def applied (s : State) (name : String) := (bound s name).slotValue .undef
def born (s : State) (name : String) :=
  let q := applied s name
  let p := FunctionNew.Base.fresh 0 (.object s.memory.nodes.length)
  ({q with memory := (q.memory.allocate p).2} : State)

def observed (s : State) (name : String) :=
  (born s name).slotValue (.object (s.memory.nodes.length+1))

def Pair (strict : Bool) (s : State) (name : String) (old : V) :=
  let (id,t) := ordinary s.memory name 0
  let a := (bound s name).memory
  let b := (applied s name).memory
  let c := (observed s name).memory
  s.memory.node global = some s.owner ∧
  s.memory.node id = none ∧
  t.node id = some (FunctionNew.ordinaryFunction name 0 s.memory.nodes.length) ∧
  GlobalVar.Placed global deny strict t (key name) (.object id) a ∧
  read a (key name) (.object id) ∧
  CallTarget.Recorded strict old (call global strict id .absent []) a b ∧
  read b slot .undef ∧ read b (key name) (.object id) ∧
  CallTarget.New strict id id [] .undef b b.nodes.length c ∧
  read c slot (.object id) ∧ read c (key name) (.object id)

def Valid (s : State) (name : String) (old : V) :=
  let (id,t) := ordinary s.memory name 0
  let a := (bound s name).memory
  let b := (applied s name).memory
  let c := (observed s name).memory
  s.memory.node global = some s.owner ∧
  GlobalVar.place global t (key name) (.object id) = some a ∧
  Objects.get deny a global (key name) (.object global) 1 = some (Objects.Completion.normal (Objects.Value.object id),a) ∧
  save old (call global false id .absent []) a = some (Objects.Completion.normal Objects.Value.undef,b) ∧
  Objects.get deny b global (key name) (.object global) 1 = some (Objects.Completion.normal (Objects.Value.object id),b) ∧
  Objects.get deny b id (key "prototype") (.object id) b.nodes.length =
    some (Objects.Completion.normal (Objects.Value.object s.memory.nodes.length),b) ∧
  body id id [] .undef b.nodes.length (born s name).memory = some (Objects.Completion.normal Objects.Value.undef,c) ∧
  Objects.get deny c global slot (.object global) 1 = some (Objects.Completion.normal (Objects.Value.object id),c) ∧
  Objects.get deny c global (key name) (.object global) 1 = some (Objects.Completion.normal (Objects.Value.object id),c)

theorem checked (strict : Bool) (ok : Valid s name old) : Pair strict s name old := by
  obtain ⟨node,placed,look,direct,again,proto,created,result,binding⟩ := ok
  have recorded := CallTarget.recorded strict (e := call global strict
    (ordinary s.memory name 0).1 .absent []) direct
  have pair := FunctionNew.pair s.memory name 0
  exact ⟨node,pair.2.2.1,pair.2.2.2.2.1,GlobalVar.placed _ placed _,
    get_iff.mpr look,recorded,recorded.2.2,get_iff.mpr again,
    CallTarget.constructed _ (get_iff.mpr proto) rfl created,
    get_iff.mpr result,get_iff.mpr binding⟩

def one := observed first "withSpaces"
def two := observed (one.slotValue null) "withLineBreaks"
def three := observed two "withSLDC"
def four := observed three "withMLC"

def Complete (strict : Bool) :=
  Reserved strict ∧ Pair strict first "withSpaces" null ∧
  GlobalVar.Assigned global deny strict one.memory slot (.object 7) null (one.slotValue null).memory ∧
  Pair strict (one.slotValue null) "withLineBreaks" null ∧
  Pair strict two "withSLDC" (.object 10) ∧ Pair strict three "withMLC" (.object 13) ∧
  read four.memory slot (.object 16)

theorem complete (strict : Bool) : Complete strict := by
  refine ⟨reserved strict,checked _ ?_,GlobalVar.assigned _ rfl _,checked _ ?_,checked _ ?_,
    checked _ ?_,get_iff.mpr rfl⟩
  all_goals exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.TargetLines
