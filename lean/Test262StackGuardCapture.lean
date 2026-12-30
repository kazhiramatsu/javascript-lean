import Test262StackGuardOwn

/-!
A global var observed is instantiated once and survives all iterations. Reserve one private heap node for its binding. The nested setter mutates just that node. Reading it through Get gives the actual string. The missing-setter path preserves the binding and never calls the supplied getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StackGuard
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorIdentity (Target place isError Branded)
open ErrorFamily (Family)
open StackAccess (Store V Realm Role key home getter setter start unused callbacks getStack)

open StackProbe (Frame Made make initial depth address object group)
open StackAccess (Render)
open ErrorIdentity (prototypeKey)

open StackNative (Extends noString hasString frameEdit)

open StackAccess (setStack)

def observed := varKey "observed"
def cell (x : V) : Object := { properties := [(observed,.data x true true false)] }
def env := start.nodes.length
def opened := (place start false (cell .undef)).2

structure Scope (h : Store) (x : V) : Prop where
  frame : Frame h
  slot : h.node env = some (cell x)

theorem beginScope : Scope opened .undef :=
  ⟨initial.placed _ _,ErrorIdentity.place_node _ _ _⟩

theorem Scope.alloc (ok : Scope h x) (b : Bool) (o : Object) : Scope (place h b o).2 x :=
  ⟨ok.frame.placed _ _,ErrorIdentity.place_preserves b o ok.slot⟩

def assign (setterId : ObjectId) : Hooks := fun fn _ args h =>
  if fn = setterId then (.normal .undef,h.setNode env (cell (args.headD .undef))) else
    (.throwValue (.symbol 999),h)

theorem Scope.rebind (ok : Scope h x) (v : V) : Scope (h.setNode env (cell v)) v :=
  ⟨frameEdit ok.frame (Nat.le_refl _) _,Heap.node_setNode ok.slot _⟩

theorem Scope.write (ok : Scope h x) (v : V) :
    Set unused h env observed v (.object env) 1 (.normal true,h.setNode env (cell v)) :=
  ⟨_,.own ok.slot (show (cell x).own observed = some (.data x true true false) from rfl),
    .data (.replace ok.slot rfl)⟩

theorem Scope.sees (ok : Scope h x) :
    Get unused h env observed (.object env) 1 (.normal x,h) :=
  ⟨_,.own ok.slot (show (cell x).own observed = some (.data x true true false) from rfl),.data⟩

theorem Scope.edit (ok : Scope h x) (ne : env ≠ i) (o : Object) (stable : Frame (h.setNode i o)) :
    Scope (h.setNode i o) x := ⟨stable,(h.node_setNode_other ne _).trans ok.slot⟩

def func (name : String) (n : Nat) := GeneratorMeta.fn Target.here.functionRoot name n

def placed (h : Store) (o : Object) := (place h false o).2

inductive Recorded (h : Store) (f : Family) (s v : Text) : Store → Prop where
  | done : Made h f s i u →
      place u false (func "get" 0) = (g,a) →
      place a false (func "set" 1) = (p,b) →
      P.Own b i (.accessor (some g) (some p) false true) c →
      setStack (assign p) c home (.object i) (text v) = some (.normal .undef,t) →
      Set unused c env observed (text v) (.object env) 1 (.normal true,t) →
      Get unused t env observed (.object env) 1 (.normal (text v),t) →
      Recorded h f s v t

theorem record (ok : Scope h x) (f : Family) (s v : Text) :
    ∃ t, Recorded h f s v t ∧ Scope t (text v) := by
  have made := make ok.frame f s
  let u := (place h true (object f s)).2
  let a := placed u (func "get" 0)
  let p := a.nodes.length
  let d := Descriptor.accessor (some u.nodes.length) (some p) false true
  have after := ((ok.alloc true (object f s)).alloc false (func "get" 0)).alloc false (func "set" 1)
  have node := ErrorIdentity.place_preserves false (func "set" 1)
    (ErrorIdentity.place_preserves false (func "get" 0) made.node)
  have own := P.create after.frame ok.frame.size node rfl rfl d
  have bound := after.edit (Nat.ne_of_lt (Heap.node_lt ok.slot)) _ own.frame
  have written := bound.rebind (text v)
  obtain ⟨o,atSlot,slot⟩ := own.node
  refine ⟨_,.done made rfl rfl own ?_ (bound.write _) written.sees,written⟩
  rw [invoke atSlot slot (distinct_home ok.frame.size)]
  unfold assign
  split
  · rfl
  next ne => exact False.elim (ne rfl)

inductive NoSetter (h : Store) (f : Family) (s v : Text) : Store → Prop where
  | done : Made h f s i u →
      place u false (func "get" 0) = (g,a) →
      P.Own a i (.accessor (some g) none false true) t →
      (∀ call, setStack call t home (.object i) (text v) = some (.typeError,t)) →
      NoSetter h f s v t

theorem denied (ok : Scope h x) (f : Family) (s v : Text) :
    ∃ t, NoSetter h f s v t ∧ Scope t x := by
  have made := make ok.frame f s
  let u := (place h true (object f s)).2
  let d := Descriptor.accessor (some u.nodes.length) none false true
  have after := (ok.alloc true (object f s)).alloc false (func "get" 0)
  have node := ErrorIdentity.place_preserves false (func "get" 0) made.node
  have own := P.create after.frame ok.frame.size node rfl rfl d
  have bound := after.edit (Nat.ne_of_lt (Heap.node_lt ok.slot)) _ own.frame
  obtain ⟨o,atSlot,slot⟩ := own.node
  exact ⟨_,.done made rfl own (fun call => missing atSlot slot (distinct_home ok.frame.size) call v),bound⟩

end JsProof.Test262.StackGuard
