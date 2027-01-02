import JSourceGetterReceiver

/-! Read a compact object graph with the same ordinary rules used by
    Test262. Object 0 represents the root, 1 the holder, 2 the child
    and 3 the single callable. The extra field records all calls.
    In particular, an unset getter cannot simulate a call returning
    undefined. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}
variable {g setter : Option Nat} {receiver : E .t_value} {fn : E .t_object_loc}


inductive Accessor.Example where
  | identity | restricted | noGetter

def Accessor.Example.attr : Accessor.Example → Descriptor
  | .identity => .accessor (some 3) none true true
  | .restricted => .accessor (some 3) (some 3) false false
  | .noGetter => .accessor none (some 3) false false

abbrev Accessor.Log := List (Nat × Objects.Value × List Objects.Value)

def Accessor.Example.graph (sample : Accessor.Example) (word : Text) : Objects.Heap Accessor.Log :=
  ⟨[{},({ prototype := some 0 } : Object).put (.string word) sample.attr,
    { prototype := some 1 },{ prototype := some 0 }],[]⟩

def Accessor.Example.run (sample : Accessor.Example) : Objects.Calls Accessor.Log :=
  fun id this args h =>
    let state := { h with extra := (id,this,args) :: h.extra }
    if id = 3 then
      match sample with
      | .identity => (.normal this,state)
      | .restricted | .noGetter => (.typeError,state)
    else (.throwValue .undef,state)

def Accessor.Example.observation (sample : Accessor.Example) (word : Text) :
    Objects.Outcome Accessor.Log Objects.Value :=
  let h := sample.graph word
  let called := { h with extra := [(3,.object 2,[])] }
  match sample with
  | .identity => (.normal (.object 2),called)
  | .restricted => (.typeError,called)
  | .noGetter => (.normal .undef,h)

theorem Accessor.Example.search (sample : Accessor.Example) (word : Text) :
    Objects.Search (sample.graph word) 2 (.string word) 2 (some ⟨1,sample.attr⟩) :=
  .parent (o := {prototype := some 1}) rfl rfl rfl
    (.own (o := ({prototype := some 0} : Object).put (.string word) sample.attr)
      rfl (Object.own_put _ _ _))

theorem Accessor.Example.get (sample : Accessor.Example) (word : Text) :
    Objects.Get sample.run (sample.graph word) 2 (.string word) (.object 2) 2
      (sample.observation word) := by
  refine ⟨_,sample.search word,?_⟩
  cases sample with
  | identity => exact .getter
  | restricted => exact .getter
  | noGetter => exact .missing

theorem Accessor.Example.measured (sample : Accessor.Example) (word : Text) :
    Objects.get sample.run (sample.graph word) 2 (.string word) (.object 2) 2 =
      some (sample.observation word) :=
  Objects.get_iff.mp (sample.get word)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.Example.search
#print axioms JsProof.JSCert.Source.Accessor.Example.get
#print axioms JsProof.JSCert.Source.Accessor.Example.measured
