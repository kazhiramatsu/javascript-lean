import Test262TypedArrayRun
import ObjectAssignPlan

/-! Callee resolution, the optional property error and evaluation of
every actual argument. An early TypeError leaves the original state. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayBrands
open Objects

inductive Invocation : Store → Dispatch → Ref → List Atom → Observation → Store → Prop where
  | early : Ref.get r h = some (seen,base) → beforeArgs kind seen = some why →
      Invocation h kind r args (.fail why) h
  | complete : Ref.get r h = some (.returned fn,base) →
      beforeArgs kind (.returned fn) = none →
      Evaluated h args actuals t →
      dispatch t fn base actuals kind = some result →
      Invocation h kind r args result t

def Observes (h : Store) (probe : Probe) (result : Observation) (t : Store) : Prop :=
  match probe with
  | .invoke kind r args => Invocation h kind r args result t
  | _ => probe.eval h = some (result,t)

variable {h t : Store} {kind : Dispatch} {r : Ref} {args : List Atom}
  {result : Observation} {probe : Probe} {base : V}

theorem invoke_iff :
    invoke h kind r args = some (result,t) ↔ Invocation h kind r args result t := by
  constructor
  · intro ok
    rw [invoke] at ok
    obtain ⟨⟨seen,self⟩,found,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    cases early : beforeArgs kind seen with
    | some why =>
      rw [early] at rest
      cases rest
      exact .early found early
    | none =>
      rw [early] at rest
      cases seen with
      | fail why => cases early
      | returned fn =>
        obtain ⟨⟨actuals,last⟩,eval,more⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨answer,call,eq⟩ := Assign.bind_some_iff.mp more
        cases eq
        exact .complete found early (values_iff.mp eval) call
  · intro ok
    cases ok with
    | early found bad =>
      rw [invoke,found]
      dsimp only [Bind.bind,Option.bind]
      rw [bad];rfl
    | complete found ready steps done =>
      rw [invoke,found]
      dsimp only [Bind.bind,Option.bind]
      rw [ready]
      dsimp only
      rw [values_iff.mpr steps]
      dsimp only [Bind.bind,Option.bind]
      rw [done];rfl

theorem observes_iff :
    probe.eval h = some (result,t) ↔ Observes h probe result t := by
  cases probe with
  | invoke => exact invoke_iff
  | _ => exact Iff.rfl

theorem no_arguments (bad : r.get h = some (.returned .undef,base)) :
    invoke h .call r args = some (.fail .reference,h) :=
  invoke_iff.mpr (.early bad rfl)

theorem arguments_first {actuals : List V}
    (bad : r.get h = some (.returned .undef,base))
    (eval : Evaluated h args actuals t) :
    invoke h .direct r args = some (.fail .callable,t) :=
  invoke_iff.mpr (.complete bad rfl eval rfl)

theorem via_call {site : Site} {key : String} {e : Entry}
    {self : V} {tail : List V}
    (resolved : resolve site key = some e) (extracted : r.get h = some (.returned (.object e.id),base))
    (eval : Evaluated h args (self :: tail) t)
    (done : enter t self tail e.route = some result) :
    invoke h .call r args = some (result,t) := by
  refine invoke_iff.mpr (.complete extracted rfl eval ?_)
  have callable := (method_flags t resolved).1
  rw [dispatch,callable]
  change call t (.object e.id) self tail = _
  rw [call,callable]
  change (t.node e.id).bind (fun obj => match obj with
    | .abstractCtor => some (.fail .abstractBody)
    | .method entry => enter t self tail entry.route
    | _ => none) = _
  rw [method_node t resolved]
  exact done

end JsProof.Test262.TypedArrayBrands
