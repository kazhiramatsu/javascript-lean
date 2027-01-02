import JSourceNestedExecution

/-!
Each stage leaves an arguments object containing its input and a
distinct parameter binding containing its output. Reading both from
the final heap checks the direction of value flow across call boundaries.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Nested
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

variable {s t : T} {j : Nat} {fns : List Pipe.Ref}

structure Slot (s : T) (indexNumber : Nat) (arg result : Flow.Val) : Prop where
  contents : ArgObject.Contents s (indexNumber+1) [arg]
  args : getKey ((getKey (s.atN 1) (index indexNumber)).atN 0) (units Script.Global.arguments) =
    pair Immutable.fixed (ArgObject.addr (indexNumber+1))
  parameter : getKey ((getKey (s.atN 1) (index indexNumber)).atN 0) GuardInput.key =
    pair (mode false) (.val result)

theorem Slot.argument (h : Slot s i x y) :
    Property.readOwn s (ArgObject.addr (i+1)) (.string (ByteIndex.digits 0)) = some (.fresh x) :=
  h.contents.read.2.2.2 0 x rfl

theorem Slot.bound (h : Slot s i x y) : Bound (s.atN 1) (index i) := by
  apply Classical.byContradiction
  intro absentKey
  have eq := h.parameter
  rw [getKey_missing absentKey absent] at eq
  exact (by decide : "None" ≠ ",") (congrArg T.tag eq)

theorem Slot.keep (h : Slot s i x y) (prior : Pipeline.Prior s t) : Slot t i x y := by
  have live : IsObj (getObj s (ArgObject.addr (i+1))) :=
    ⟨_,_,_,h.contents,by simp [ArgObject.tag,units,T.ok],Script.Global.atom_clean _⟩
  constructor
  · exact (prior.1 _ live).trans h.contents
  · rw [prior.2 _ h.bound]
    exact h.args
  · rw [prior.2 _ h.bound]
    exact h.parameter

def cell (n j : Nat) := n + 3 * j

theorem slots (live : Pipe.Resident st.val fns ps) (active : Pipe.Active st recv x)
    (alloc : Allocation st.val n) (run : Pipe.Calls cfg caller recv st fns x after y)
    (hit : j < ps.length) :
    Slot after.val (cell n j) (Pipe.apply (ps.take j) x) (Pipe.apply (ps.take (j+1)) x) := by
  induction ps generalizing st x n j fns with
  | nil => cases hit
  | cons p ps ih =>
    cases live with
    | @cons fn fns _ _ body rest =>
      obtain ⟨mid,called⟩ := DefaultCall.start (active.enter body) cfg
      have frame := called.footprint alloc
      have preserved : Pipe.Preserved st.val mid.val :=
        fun key here => frame.read ((active.basis.state.domain _).mp here)
      have still := rest.preserve preserved
      have tail := (Pipe.Calls.cons_iff (p := p) called).mp run
      have next := active.next (p := p) called
      cases j with
      | zero =>
        have head : Slot mid.val n x (p.output x) := ⟨frame.contents,frame.args,frame.parameter⟩
        obtain ⟨post,h⟩ := Pipe.execute cfg still next frame.final
        obtain ⟨rfl,rfl⟩ := (h.exact _ _ _).mp tail
        exact head.keep ⟨h.objects,h.environments⟩
      | succ j =>
        have restBound : j < ps.length := Nat.lt_of_succ_lt_succ hit
        rw [show cell n (j+1) = cell (n+3) j by unfold cell; omega]
        exact ih still next frame.final tail restBound

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.Slot.argument
#print axioms JsProof.JSCert.Source.Nested.Slot.bound
#print axioms JsProof.JSCert.Source.Nested.Slot.keep
#print axioms JsProof.JSCert.Source.Nested.slots
