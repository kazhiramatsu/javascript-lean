import Test262SmTargetMethodsRealm

/-!
Use the original receiver for accessor dispatch even through the prototype. The getter takes no arguments and a setter gets exactly one, with no newTarget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetMethods
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

abbrev cell := FunctionNew.Base.fresh 0 (.object 4)

structure Route (h : Store) (recv owner f depth : Nat) (m : Members) (e : Bool) : Prop where
  methodLookup : Search h recv (key m.method) depth (some ⟨owner,method f e⟩)
  accessorLookup : Search h recv (key m.accessor) depth (some ⟨owner,paired f e⟩)
  bodies : Functions m f h

theorem Owner.direct {h i f m e} (o : Owner h i f m e) : Route h i i f 1 m e := by
  obtain ⟨obj,node,a,b⟩ := o.members
  exact ⟨.own node a,.own node b,o.closures⟩

theorem Owner.inherited {h i f m e} (o : Owner h 4 f m e) (member : h.node i = some cell) :
    Route h i 4 f 2 m e :=
  ⟨.parent member rfl rfl o.direct.methodLookup,.parent member rfl rfl o.direct.accessorLookup,
    o.closures⟩

variable {h : Store} {recv owner f depth : Nat} {m : Members} {e : Bool}

theorem Route.called (ok : Route h recv owner f depth m e) (call : Calls Unit) :
    Get call h recv (key m.method) (.object recv) depth (.normal (.object f),h) :=
  ⟨_,ok.methodLookup,.data⟩

theorem Route.getter (ok : Route h recv owner f depth m e) (call : Calls Unit) :
    Get call h recv (key m.accessor) (.object recv) depth (call (f+1) (.object recv) [] h) :=
  ⟨_,ok.accessorLookup,.getter⟩

theorem Route.setter (ok : Route h recv owner f depth m e) (call : Calls Unit) (v : V) :
    Objects.Set call h recv (key m.accessor) v (.object recv) depth
      ((call (f+2) (.object recv) [v] h).map (fun _ => true)) :=
  ⟨_,ok.accessorLookup,.setter⟩

def frame (strict : Bool) (f recv : Nat) (args : List V) :=
  CallTarget.call 0 strict f (.explicit recv) args

-- A normal completion of the checks returns undefined. Undefined is
-- discarded by [[Set]], which returns true. The assignment expression
-- itrecv evaluates to its right-hand operand.
def respond (f recv : Nat) (args : List V) : Calls Unit := fun id receiver xs t =>
  if id = f ∧ receiver = .object recv ∧ xs = args then (.normal .undef,t) else (.typeError,t)

structure Entered (strict : Bool) (f recv : Nat) (actual expected : List V) : Prop where
  args : (frame strict f recv actual).args = expected
  receiver : (frame strict f recv actual).receiver = some (.object recv)
  target : ∀ outer, getNewTarget (some (frame strict f recv actual)::outer) = some .undef

theorem enter_iff {strict f recv actual expected} :
    Entered strict f recv actual expected ↔ actual = expected :=
  ⟨fun ok => ok.args,fun ok => ⟨ok,rfl,fun _ => rfl⟩⟩

theorem response (f recv : Nat) (xs : List V) (h : Store) :
    respond f recv xs f (.object recv) xs h = (.normal .undef,h) :=
  by unfold respond; rw [ite_eq_left (And.intro rfl ⟨rfl,rfl⟩)]

variable {g : Group} {strict : Bool}

structure MethodCall (h : Store) (recv f depth : Nat) (strict : Bool) (g : Group) : Prop where
  read : Get deny h recv (key g.body.method) (.object recv) depth (.normal (.object f),h)
  called : Entered strict f recv [num g.argument] [num g.body.methodValue]

structure GetterCall (h : Store) (recv f depth : Nat) (strict : Bool) (g : Group) : Prop where
  read : Get (respond (f+1) recv []) h recv (key g.body.accessor) (.object recv) depth
    (.normal .undef,h)
  called : Entered strict (f+1) recv [] []

structure SetterCall (h : Store) (recv f depth : Nat) (strict : Bool) (g : Group) : Prop where
  written : Objects.Set (respond (f+2) recv [num g.assigned]) h recv (key g.body.accessor)
    (num g.assigned) (.object recv) depth (.normal true,h)
  called : Entered strict (f+2) recv [num g.assigned] [num g.body.setterValue]

theorem getter (ok : Route h recv owner f depth g.body e) :
    GetterCall h recv f depth strict g := by
  have read := ok.getter (respond (f+1) recv [])
  rw [response] at read
  exact ⟨read,enter_iff.mpr rfl⟩

theorem setter (ok : Route h recv owner f depth g.body e)
    (eq : [num g.assigned] = [num g.body.setterValue]) :
    SetterCall h recv f depth strict g := by
  have write := ok.setter (respond (f+2) recv [num g.assigned]) (num g.assigned)
  rw [response] at write
  exact ⟨write,enter_iff.mpr eq⟩

end JsProof.Test262.SmTargetMethods
