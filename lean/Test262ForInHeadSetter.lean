import Test262ForInScopeProbes
import ObjectArrayDescriptor

/-!
The setter on Array.prototype is itself a new index of an array.
Its definition updates the prototype's length. The later assignment
uses ordinary [[Set]], preserves its receiver across prototype lookup
and cannot reach the array receiver's [[DefineOwnProperty]].
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInHead
open JsProof.Values (Text)
open ForOf.Lexical (Atom Memory Answer globals load num destructured readVar)
open GeneratorMeta (ascii str)

def one := Objects.Assign.indexKey 1
def slot : Objects.Properties.Fields := { setter := some (some 3) }

def proto := Objects.Arrays.build (some 2) 0 []
def install := Objects.Arrays.element proto 0 true one slot

def installed := Objects.Arrays.withLength (proto.put one (.accessor none (some 3) false false))
    2 true

theorem setup : install = some installed := rfl

theorem recorded :
    Objects.Arrays.Element proto 0 true one slot installed ∧
    Objects.Arrays.lengthOf installed = some (2,true) ∧
    installed.own one = some (.accessor none (some 3) false false) :=
  ⟨Objects.Arrays.element_iff.mp setup,rfl,rfl⟩

structure Event where
  target : Objects.ObjectId
  receiver : Atom
  args : List Atom
  deriving DecidableEq

structure State where
  value : Atom := .undef
  trace : List Event := []
  deriving DecidableEq

def invoke : Objects.Calls State := fun fn receiver args h =>
  let value := args.headD .undef
  (.normal .undef,{h with extra := ⟨value,h.extra.trace ++ [⟨fn,receiver,args⟩]⟩})

def array (first : Atom) := Objects.Arrays.build (some 1) 1 [some first]

def world (a p : Objects.Object) (s : State) : Objects.Heap State :=
  ⟨[a,p,{},{}],s⟩

def sent (s : State) (v : Atom) : State :=
  ⟨v,s.trace ++ [⟨3,.object 0,[v]⟩]⟩

theorem inherited (first v : Atom) (s : State) :
    Objects.Set invoke (world (array first) installed s) 0 one v (.object 0) 2
      (.normal true,world (array first) installed (sent s v)) :=
  ⟨some ⟨1,.accessor none (some 3) false false⟩,
    .parent rfl rfl rfl (.own rfl recorded.2.2),.setter⟩

def accepted : Objects.Outcome State Bool → Option (Objects.Heap State)
  | (.normal true,h) => some h
  | _ => none

def put (first v : Atom) (s : State) : Option (Objects.Heap State) := do
  let p ← install
  let a ← Objects.Arrays.literal (some 1) [some first]
  (Objects.set invoke (world a p s) 0 one v (.object 0) 2).bind accepted

theorem put_exact (first v : Atom) (s : State) :
    put first v s = some (world (array first) installed (sent s v)) := by
  change (Objects.set invoke (world (array first) installed s) 0 one v (.object 0) 2).bind
      accepted = _
  rw [Objects.set_iff.mp (inherited first v s)]
  rfl

theorem after_set {first v : Atom} {s h} (ok : put first v s = some h) :
    h.extra = sent s v ∧ h.node 0 = some (array first) ∧ h.node 1 = some installed ∧
      Objects.Arrays.lengthOf (array first) = some (1,true) ∧ (array first).own one = none := by
  rw [put_exact] at ok
  cases ok
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ForInHead
