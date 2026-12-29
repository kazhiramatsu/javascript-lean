import Test262JSONWrapper
import Test262JSONStringRealm

/-! The initial replacer receives the freshly created root as this,
the empty string as key and the original object as its value. The
captured holder survives the callback's implicit undefined return. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONReplacerHolder
open Objects
open Values (Text)
open GeneratorMeta (V Store)
open JSONWrapper (live State empty setter parent)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

def input : V := .object live.nodes.length
def value := live.allocate (Reviver.fresh 0)
def fn := value.2.nodes.length
def source := (value.2.allocate (Reviver.fresh 0)).2
def holder := source.nodes.length
def initial : State := JSONReviver.initial source none
def result : State := JSONWrapper.result source input

def invoke (s : State) (i : ObjectId) (receiver : V) (args : List V) :
    Option (Outcome (Option ObjectId) V) := do
  let .object obj := receiver | none
  guard (decide (i = fn ∧ s.extra = none ∧ args = [.primitive (.text []),input]))
  return (.normal .undef,{s with extra := some obj})

theorem invoked {s i recv args out} (ok : invoke s i recv args = some out) :
    ∃ obj, recv = .object obj ∧ i = fn ∧ s.extra = none ∧
      args = [.primitive (.text []),input] ∧ out = (.normal .undef,{s with extra := some obj}) := by
  cases recv with
  | object obj =>
    unfold invoke at ok
    obtain ⟨_,allowed,done⟩ := bind_some_iff.mp ok
    obtain ⟨a,b,c⟩ := of_decide_eq_true (acceptedGuard allowed)
    cases done
    exact ⟨obj,rfl,a,b,c,rfl⟩
  | _ => cases ok

def read (s : State) : V → Text → Option (Outcome (Option ObjectId) V)
  | .object i,key => Objects.get setter s i (.string key) (.object i) s.nodes.length
  | _,_ => none

def ops : JSONSetup.Ops (Option ObjectId) where
  writer := { JSONWriteHeap.world source with
    getV := read, callable := fun i => i == fn || i == 2, call := invoke }
  boxedKey _ _ := none
  boxedSpace _ _ := none

theorem data_slot :
    Objects.Properties.Applied (Reviver.fresh 0) empty (.full (.fresh input))
      (Reviver.root 0 input) := Objects.Properties.define_iff.mp rfl

theorem counterfactual :
    let (i,h) := initial.allocate (Reviver.fresh 0)
    Objects.Set setter h i empty input (.object i) 2 (JSONLive.raised h) :=
  JSONWrapper.assignment_throws rfl (Heap.node_allocate _ _) input

theorem observed :
    JSONSetup.Run ops 3 0 initial input (.object fn) .undef (.normal none,result) :=
  JSONSetup.run_iff.mp rfl

theorem actual_call :
    let h := (initial.allocate (Reviver.root 0 input)).2
    invoke h fn (.object holder) [.primitive (.text []),input] =
      some (.normal .undef,result) := by rfl

end JsProof.Test262.JSONReplacerHolder
