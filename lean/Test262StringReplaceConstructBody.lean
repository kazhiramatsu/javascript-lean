import Test262StringReplaceConstructAdd

/-! The generated body is sloppy and has no formal parameters.
CreateMappedArgumentsObject therefore has an empty parameter map.
The ordinary indexed Get is proved for any three supplied values. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceConstruct
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open RegExpIterator (globalId)

def actuals (fn : ObjectId) (vs : List Objects.Value) :=
  ArgumentScripts.withMethods false (Arguments.visible 0 vs) fn iterator

def enter (h : World) (fn : ObjectId) (vs : List Objects.Value) :=
  h.allocate (actuals fn vs)

theorem index_one (fn : ObjectId) (x y z : Objects.Value) :
    (actuals fn [x,y,z]).own (Assign.indexKey 1) = some (.fresh y) := by
  rw [actuals,ArgumentScripts.withMethods,Object.own_put_other _ (by decide),
    Object.own_put_other _ (by decide),Arguments.initial_index 0 [x,y,z] 1 (show 3 ≤ Arrays.maxLength by decide) (by decide)]
  rfl

def Entered (h : World) (fn : ObjectId) (args : List Objects.Value) (i : ObjectId) (t : World) :=
  ArrayCallback.bindThis (fun _ _ => none) globalId false h .undef =
    some (.object globalId,h) ∧
  ArgumentScripts.aliases 0 [] args = [] ∧ h.node i = none ∧
  t.node i = some (actuals fn args)

theorem entered (h : World) (fn : ObjectId) (args : List Objects.Value) :
    Entered h fn args (enter h fn args).1 (enter h fn args).2 :=
  ⟨rfl,rfl,h.allocate_fresh _,h.node_allocate _⟩

theorem Entered.second (yes : Entered h fn [x,y,z] i t) :
    Get StringScripts.getter t i (Assign.indexKey 1) (.object i) 1 (.normal y,t) :=
  ⟨_,.own yes.2.2.2 (index_one fn x y z),.data⟩

def callback (fn : ObjectId) (c : Code) : StringCallback.Callback := fun h args => do
  guard (decide (args.length = 3))
  let (i,t) := enter h fn args
  match c with
  | .empty => return (.normal .undef,t)
  | .offset n =>
    let (.normal x,u) ← get StringScripts.getter t i (Assign.indexKey 1) (.object i) 1 | none
    let r ← add x n
    return (.normal (.primitive (.number r)),u)

inductive Returned (h : World) (fn : ObjectId) (args : List Objects.Value) :
    Code → Outcome State Objects.Value → Prop where
  | empty : Entered h fn args i t → Returned h fn args .empty (.normal .undef,t)
  | offset : Entered h fn args i t →
      Get StringScripts.getter t i (Assign.indexKey 1) (.object i) 1 (.normal x,u) →
      Exact x k r → Returned h fn args (.offset k) (.normal (.primitive (.number r)),u)

theorem returned (ok : callback fn c h args = some out) : Returned h fn args c out := by
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
  cases c with
  | empty => cases rest; exact .empty (entered ..)
  | offset =>
    obtain ⟨⟨r,t⟩,got,rest⟩ := Assign.bind_some_iff.mp rest
    cases r with
    | normal =>
      obtain ⟨n,sum,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .offset (entered ..) (get_iff.mpr got) (exact_sum sum)
    | _ => cases rest

theorem Returned.addition
    (ok : Returned h fn [x,y,z] (.offset k) out) :
    ∃ r u, Exact y k r ∧ out = (.normal (.primitive (.number r)),u) := by
  cases ok with
  | offset origin read sum =>
    have got := (get_iff.mp read).symm.trans (get_iff.mp origin.second)
    cases got
    exact ⟨_,_,sum,rfl⟩

end JsProof.Test262.StringReplaceConstruct
