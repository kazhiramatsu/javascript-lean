import JFlowFrames

/-!
A direct local lives in the first frame of a function. Introducing
a name changes lookup for that name and preserves every other lookup.
The frames are discarded on return. A reserved lexical binding needs
a different rule because its cell belongs to the shared heap.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Locals
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers
variable {m : Module} {s : World} {keys : List String} {input : InputsByName}
  {name x : String} {w : Bool} {v : Int} {sys : Machine}

def extend (s : World) (w : Bool) (name : String) (v : Int) : World :=
  {s with frames := match s.frames with
    | [] => []
    | frame::tail => (⟨name,.direct (big v),w⟩ :: frame) :: tail}

theorem entered (frame : Local m s keys input) :
    Runs sys (Act.declare w name (big v)) s (.ok ()) (extend s w name v) := by
  obtain ⟨head,tail,eq⟩ := frame.active
  apply Runs.read
  dsimp only [extend]
  rw [eq]
  exact .write .done

theorem lookup (frame : Local m s keys input) :
    Module.lookup m (extend s w name v) x =
      if x == name then some (big v) else Module.lookup m s x := by
  obtain ⟨head,tail,eq⟩ := frame.active
  let cell : Cell := ⟨name,.direct (big v),w⟩
  have find : Env.find x (extend s w name v).frames =
      if name == x then some cell else Env.find x s.frames := by
    dsimp only [extend]
    rw [eq,Env.find,Env.find,List.find?_cons]
    dsimp only
    cases name == x <;> rfl
  unfold Module.lookup Module.reference
  rw [find]
  by_cases same : x = name
  · subst x
    have cmp : (name == name) = true := @decide_eq_true _ (String.decEq name name) rfl
    rw [cmp]
    rfl
  · have cmp : (name == x) = false := @decide_eq_false _ (String.decEq name x) (Ne.symm same)
    have rev : (x == name) = false := @decide_eq_false _ (String.decEq x name) same
    rw [cmp,rev]
    rfl

theorem extended (frame : Local m s keys input) :
    Local m (extend s w name v) (name :: keys) (put name v input) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨first,tail,eq⟩ := frame.active
    dsimp only [extend]
    rw [eq]
    exact ⟨_,_,rfl⟩
  · intro key member
    rw [lookup frame,put]
    cases cmp : key == name with
    | true => rfl
    | false =>
      have different : key ≠ name := fun eq => by
        subst key
        have self : (name == name) = true := @decide_eq_true _ (String.decEq name name) rfl
        cases cmp.symm.trans self
      exact frame.read key ((List.mem_cons.mp member).resolve_left different)
  · intro key free id found
    have diff : key ≠ name := fun eq => free (List.mem_cons.mpr (.inl eq))
    have cmp : (key == name) = false := @decide_eq_false _ (String.decEq key name) diff
    rw [lookup frame,cmp]
    exact frame.parent key (fun later => free (.tail name later)) id found

end JsProof.JSCert.FlowBridge.Locals
