import JSourceDefaultCallSeries

/-!
Observe the sequence of returned values of an accepted source starting
in the initial state. The heap is threaded through every call. Different
function declarations are allowed different internal activation records.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.DefaultCall
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal atom_clean)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st ready after : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {seen : E .t_out} {fn : E .t_object_loc} {scope : E (.seq .t_env_loc)}
  {args : E (.seq .t_value)} {recv : E .t_value} {vs : List Flow.Val}
  {cmds : List Param.Command} {source : E .t_string} {src : String} {v : Flow.Val}
  {x r w s : T}
  {caller : Ctx} {n : Nat} {lex : Local.Path} {fresh mid post : St}
  {u t d l : T} {xs : List T}
  {ws : List Flow.Val} {recv' : E .t_value} {next : St} {u' : Flow.Val}
  {inputs : List (List Flow.Val)} {answers : List Flow.Val} {subject : Flow.Val}
  {left right : String} {p q : List Param.Command}

def Observed (cfg : Input) (src : String) (caller : Ctx) (recv : E .t_value)
    (inputs : List (List Flow.Val)) (answers : List Flow.Val) :=
  ∃ cmds n st after, Param.accept src = some cmds ∧
    Binding.Placed F.state_initial_0 Binding.root cmds (Binding.origin src) n st ∧
    Calls cfg caller (WithStmt.pointer n) recv st inputs answers after

def Inputs (inputs : List (List Flow.Val)) :=
  ∀ vs ∈ inputs, Formal.Values F.state_initial_0.val vs ∧ vs.length ≤ 10^10

theorem observed_iff (cfg : Input) (accepted : Param.accept src = some cmds)
    (receiver : Invariant.Value F.state_initial_0.val recv.val) (usable : Inputs inputs)
    (caller : Ctx) (answers : List Flow.Val) :
    Observed cfg src caller recv inputs answers ↔ answers = inputs.map (Param.result cmds) := by
  constructor
  · rintro ⟨body,n,st,after,decoded,placed,trace⟩
    have eq : body = cmds := Option.some.inj (decoded.symm.trans accepted)
    subst body
    have ok := Entering.placed (vs := []) placed receiver (by intro _ h; cases h) (by decide)
    have support : Supported st.val inputs := by
      intro vs mem
      obtain ⟨valid,small⟩ := usable vs mem
      exact ⟨valid.later placed.growth,ArgObject.decimal small⟩
    obtain ⟨_,_,_,_,unique⟩ := chain cfg ok placed.next support
    exact ((unique caller answers after).mp trace).1
  · intro eq
    obtain ⟨_,n,st,after,placed,_,_,trace,_⟩ := from_source cfg accepted receiver usable
    exact ⟨cmds,n,st,after,accepted,placed,(trace _ _ _).mpr ⟨eq,rfl⟩⟩

theorem rejected (denied : Param.accept src = none) :
    ¬ Observed cfg src caller recv inputs answers := by
  rintro ⟨_,_,_,_,accepted,_⟩
  rw [denied] at accepted
  cases accepted

theorem probe (a b : Param.Form) : Inputs [Param.probe a b] := by
  intro vs mem
  obtain rfl := List.mem_singleton.mp mem
  have empty : Formal.Values F.state_initial_0.val [] ∧ ([] : List Flow.Val).length ≤ 10^10 :=
    ⟨(by intro _ h; cases h),by decide⟩
  have bit : Formal.Values F.state_initial_0.val [Flow.flag true] ∧ [Flow.flag true].length ≤ 10^10 := by
    refine ⟨?_,by change 1 ≤ 10^10; decide⟩
    intro v member
    obtain rfl := List.mem_singleton.mp member
    exact .primitive (.boolean true)
  cases a <;> cases b <;> first | exact bit | exact empty

def plain : E .t_value := F.value_prim_1 F.undef_0

theorem plain_ok : Invariant.Value F.state_initial_0.val plain.val := by
  rw [plain,Catch.undefined_value]
  exact .primitive .undef

def Same (cfg : Input) (left right : String) :=
  ∀ (caller : Ctx) (recv : E .t_value), Invariant.Value F.state_initial_0.val recv.val →
    ∀ inputs, Inputs inputs → ∀ answers,
      Observed cfg left caller recv inputs answers ↔ Observed cfg right caller recv inputs answers

theorem same_iff (cfg : Input) (a : Param.accept left = some p) (b : Param.accept right = some q) :
    Same cfg left right ↔ Param.form p = Param.form q := by
  constructor
  · intro agree
    apply Decidable.byContradiction
    intro ne
    let vs := Param.probe (Param.form p) (Param.form q)
    have usable : Inputs [vs] := probe _ _
    have observation := agree Binding.caller plain plain_ok [vs] usable [Param.result p vs]
    rw [observed_iff cfg a plain_ok usable,observed_iff cfg b plain_ok usable] at observation
    exact Param.distinguish _ _ ne (List.cons.inj (observation.mp rfl)).1
  · intro same caller recv receiver inputs usable answers
    rw [observed_iff cfg a receiver usable,observed_iff cfg b receiver usable]
    unfold Param.result
    rw [same]

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.observed_iff
#print axioms JsProof.JSCert.Source.DefaultCall.rejected
#print axioms JsProof.JSCert.Source.DefaultCall.probe
#print axioms JsProof.JSCert.Source.DefaultCall.plain_ok
#print axioms JsProof.JSCert.Source.DefaultCall.same_iff
