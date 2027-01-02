import JFlowDirect

/-!
Function parameters and initialized lexical bindings occupy distinct
direct cells. Mutability is read from the first visible cell and is
independent of the value that cell holds.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Bindings
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers
abbrev Rights := String → Bool
def writable : Rights := fun _ => true

def shadow (rights : Rights) (key : String) (w : Bool) : Rights :=
  fun x => if key == x then w else rights x

structure Scope (m : Module) (s : World) (keys : List String) (input : InputsByName)
    (rights : Rights) : Prop where
  base : Local m s keys input
  cell : ∀ x ∈ keys, Env.find x s.frames = some ⟨x,.direct (big (input x)),rights x⟩

variable {m : Module} {s : World} {keys : List String} {input : InputsByName}
  {name : String} {w : Bool} {v : Int} {rights : Rights}

theorem initial (m : Module) (fn : Flow.Decl) (heap : Heap) (r : Val)
    (f : InputsByName) (more : List Val) :
    Scope m (Certificate.entry fn heap r (Arguments.pack fn.params f ++ more)) fn.params f writable := by
  refine ⟨Frames.entered _ _ _ _ _ _,?_⟩
  intro x used
  dsimp only [Certificate.entry]
  rw [Env.find,Arguments.find used]
  rfl

theorem nested (scope : Scope m s keys input rights) :
    Scope m {s with frames := [] :: s.frames} keys input rights :=
  ⟨⟨⟨_,_,rfl⟩,scope.base.read,scope.base.parent⟩,scope.cell⟩

theorem extended (scope : Scope m s keys input rights) :
    Scope m (Locals.extend s w name v) (name::keys) (put name v input)
      (shadow rights name w) := by
  refine ⟨Locals.extended scope.base,?_⟩
  intro x used
  have lookup : Env.find x (Locals.extend s w name v).frames =
      if name == x then some ⟨name,.direct (big v),w⟩ else Env.find x s.frames := by
    obtain ⟨head,tail,eq⟩ := scope.base.active
    dsimp only [Locals.extend]
    rw [eq,Env.find,Env.find,List.find?_cons]
    dsimp only
    cases name == x <;> rfl
  rw [lookup,shadow]
  by_cases same : name = x
  · subst x
    have eq : (name == name) = true := @decide_eq_true _ (String.decEq name name) rfl
    rw [eq,put_here]
    rfl
  · have cmp : (name == x) = false := @decide_eq_false _ (String.decEq name x) same
    have rev : (x == name) = false := @decide_eq_false _ (String.decEq x name) (Ne.symm same)
    rw [cmp,put,rev]
    exact scope.cell x ((List.mem_cons.mp used).resolve_left (Ne.symm same))

def changed (s : World) (name : String) (v : Int) :=
  {s with frames := Direct.update name (big v) s.frames}

theorem depth : (changed s name v).frames.length = s.frames.length := Direct.depth

theorem stored (scope : Scope m s keys input rights) (bound : name ∈ keys) :
    Scope m (changed s name v) keys (put name v input) rights := by
  have found (x : String) (member : x ∈ keys) :
      Env.find x (changed s name v).frames = some ⟨x,.direct (big (put name v input x)),rights x⟩ := by
    by_cases same : x = name
    · subst x
      rw [put_here]
      exact Direct.here (scope.cell name bound)
    · have cmp : (x == name) = false := @decide_eq_false _ (String.decEq x name) same
      dsimp only [changed]
      rw [Direct.other same,put,cmp]
      exact scope.cell x member
  refine ⟨⟨?_,?_,?_⟩,found⟩
  · obtain ⟨head,tail,eq⟩ := scope.base.active
    have length := depth (s := s) (name := name) (v := v)
    rw [eq] at length
    cases hit : (changed s name v).frames with
    | nil => rw [hit] at length; cases length
    | cons => exact ⟨_,_,rfl⟩
  · intro x member
    rw [Module.lookup,Module.reference,found x member]
    rfl
  · intro x free i resolved
    have diff : x ≠ name := fun eq => free (eq.symm ▸ bound)
    have before := scope.base.parent x free i resolved
    dsimp only [changed]
    unfold Module.lookup Module.reference at before ⊢
    rw [Direct.other diff]
    exact before

theorem assignment (scope : Scope m s keys input rights) (bound : name ∈ keys) :
    Env.assignment s name (big v) =
      some (Direct.result (rights name) (changed s name v).frames) := by
  rw [Env.assignment,scope.cell name bound]
  exact Direct.write (scope.cell name bound)

end JsProof.JSCert.FlowBridge.Bindings
