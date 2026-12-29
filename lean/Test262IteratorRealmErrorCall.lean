import Test262IteratorRealms

/-! The implicit TypeError of callback validation is reified in the
realm of the executing built-in before IteratorClose. The original
exception object survives close, including a second abrupt exit. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRealmError
open Objects
open IteratorRealms
open IteratorInputs (context)
open IteratorPlan (Method staticRead static_get)
open IteratorTrace (Cell Memory Response required data)
open GeneratorMeta (V key guarded)
open Assignment.Closing (close Closed)
open Iteration.Guard (Validated validate)

def callbackMethod (m : Method) :=
  match required m with
  | .function => true
  | _ => false

theorem needs_callback {m} (ok : callbackMethod m = true) : required m = .function := by
  cases m <;> first | rfl | cases ok

def invalid (h : Memory) (fn i : ObjectId) (m : Method) : Option Response := do
  guard (callbackMethod m)
  let (.typeError,t) ← validate context .fixed h .undef (required m) | none
  let (err,u) ← IteratorTrace.instanceOf t (owner fn).error
  close context.hooks u i (.throwValue (.object err))

def Invalid (h : Memory) (fn i : ObjectId) (m : Method) (out : Response) :=
  required m = .function ∧
    ∃ t err u p, Validated context .fixed h .undef (required m) (.typeError,t) ∧
      Get context.hooks.call t (owner fn).error (key "prototype") (.object (owner fn).error)
        t.nodes.length (.normal (.object p),t) ∧ t.node err = none ∧
      u.node err = some {prototype := some p} ∧
      Closed context.hooks u i (.throwValue (.object err)) out ∧
      out.1 = .throwValue (.object err)

theorem invalidated {h fn i m out} (ok : invalid h fn i m = some out) :
    Invalid h fn i m out := by
  obtain ⟨_,need,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨answer,validated,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next eq =>
    cases eq
    obtain ⟨⟨err,u⟩,fresh,ended⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨p,proto,unused,node⟩ := IteratorTrace.instanceOf_fresh fresh
    obtain ⟨got,returned,final⟩ := Assignment.Closing.close_iff.mp ended
    refine ⟨needs_callback (guarded need),_,err,u,p,Iteration.Guard.validate_iff.mp validated,
      static_get proto _,unused,node,Assignment.Closing.close_iff.mp ended,?_⟩
    cases final
    rfl
  · cases rest

def body (m : Method) : BoundForward.Call Cell := fun h fn self args => do
  let .object i := self | none
  guard args.isEmpty
  invalid h fn i m

def bind (fn i : ObjectId) : BoundForward.Binding := ⟨fn,.object i,[]⟩

theorem bound (h : Memory) (m : Method) (fn i : ObjectId) (caller : V) :
    (bind fn i).invoke (body m) h caller [] = invalid h fn i m := rfl

def method (h : Memory) (i : ObjectId) (m : Method) (r : Side) : Bool :=
  match r with
  | .main => decide (staticRead h i (key m.label) = some (.object (r.method m)))
  | .guest => prototypeRead h r &&
      decide (staticRead h r.prototype (key m.label) = some (.object (r.method m)))

def MethodRead (h : Memory) (i : ObjectId) (m : Method) (r : Side) :=
  let start := match r with
    | .main => i
    | .guest => r.prototype
  (r = .guest → PrototypeRead h r) ∧
    ∀ op : Calls Cell, Get op h start (key m.label) (.object start) h.nodes.length
      (.normal (.object (r.method m)),h)

theorem read_method {h i m r} (ok : method h i m r = true) : MethodRead h i m r := by
  cases r with
  | main => exact ⟨(by intro eq; cases eq),static_get (of_decide_eq_true ok)⟩
  | guest =>
    obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨fun _ => prototype_read first,static_get (of_decide_eq_true second)⟩

def call (h : Memory) (i : ObjectId) (m : Method) (r : Side) :=
  match r with
  | .main => body m h (r.method m) (.object i) []
  | .guest => (bind (r.method m) i).invoke (body m) h .undef []

theorem active {h i m r out} (ok : call h i m r = some out) :
    owner (r.method m) = r ∧ Invalid h (r.method m) i m out := by
  exact ⟨method_home r m,invalidated (by cases r <;> exact ok)⟩

end JsProof.Test262.IteratorRealmError
