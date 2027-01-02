import JModelAssignProxyCommand
import JModelAssignProxyAbrupt

/-! Every occurrence has an exact execution prefix, trap history and
resumption heap. The comparison instruction checks the recorded log
against the concrete earlier key list, including symbol identities. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCopy
open Objects (Heap Object ObjectId Descriptor Key Outcome)
open Objects.Assign (program Event)
open Objects.Proxies (Report)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Test262.ProxyAssignments (Realm Binding hooks methods OwnTrap KeysTrap KeyTerm KeyResult)
variable {i : ObjectId} {h u t : Realm} {k : Key} {b : Binding} {A : Type}
open Test262.ProxyAssignments (Statement Call Use initial)
open TransferVM (Walk)
variable {cmp : Bool} {xs ys items : List Statement} {a : Call} {use : Use}

abbrev Trace (cmp : Bool) := Walk (command cmp)

theorem trace_iff : Trace cmp h items t ↔ Test262.ProxyAssignments.Sequence cmp h items t :=
  (Flow.Linear.Commands.series_trace (walk:=Test262.ProxyAssignments.execute cmp) (command_effect cmp)
    (fun _ => rfl) (fun _ _ _ => rfl) items).trans (Test262.ProxyAssignments.execute_iff cmp h items t)

def Visit (cmp : Bool) (h : Realm) (xs : List Statement) (a : Call) (use : Use)
    (ys : List Statement) (t : Realm) :=
  ∃ before b i ready out after,
    Trace cmp h xs before ∧ Runs machine (prepare a) before (b,i) ready ∧
    TransferVM.History (port b) (methods b) ready (.object i) [.object b.proxy] out ∧
    Snapshot b ready i out ∧ ExactThrows b ready out ∧ use.consume out = some after ∧
    Trace cmp after ys t

theorem at_call :
    Trace cmp h (xs ++ .invoke a use :: ys) t ↔ Visit cmp h xs a use ys t := by
  rw [Trace,TransferVM.splice]
  constructor
  · rintro ⟨before,after,first,run,last⟩
    obtain ⟨b,i,ready,out,prep,seen,recorder,used⟩ := invoked_iff.mp run
    exact ⟨_,_,_,_,_,_,first,prep,seen,recorder,exact_throws seen,used,last⟩
  · rintro ⟨before,b,i,ready,out,after,first,prep,seen,recorder,_,used,last⟩
    exact ⟨_,_,first,invoked_iff.mpr ⟨_,_,_,_,prep,seen,recorder,used⟩,last⟩

theorem at_compare (tr : Trace cmp h (xs ++ .compare :: ys) t) :
    cmp = true ∧ ∃ u ks, Trace cmp h xs u ∧ u.extra.keys = some ks ∧
      u.extra.log = some ks ∧ Trace cmp u ys t := by
  obtain ⟨u,z,past,run,last⟩ := TransferVM.splice.mp tr
  obtain ⟨rfl,yes,ks,keys,log⟩ := Test262.ProxyAssignments.Performs.observed
    ((Test262.ProxyAssignments.step_iff _ _ _ _).mp ((exact_run (command_effect _ _ _)).mp run))
  exact ⟨yes,_,_,past,keys,log,last⟩

def Checked (cmp : Bool) (ss : List Statement) :=
  ss ≠ [] ∧ Test262.ProxyAssignments.Selected cmp ss ∧
    ∃ t xs a use ys, ss = xs ++ .invoke a use :: ys ∧ Visit cmp initial xs a use ys t

theorem checked : Checked cmp items ↔ items ≠ [] ∧ Test262.ProxyAssignments.Completes cmp items := by
  constructor
  · rintro ⟨ne,sel,t,xs,a,use,ys,rfl,visit⟩
    exact ⟨ne,sel,_,trace_iff.mp (at_call.mpr visit)⟩
  · rintro ⟨ne,sel,t,run⟩
    obtain ⟨xs,s,ys,rfl,hit⟩ := TransferVM.position sel.1
    cases s <;> try cases hit
    exact ⟨ne,sel,_,_,_,_,_,rfl,at_call.mp (trace_iff.mpr run)⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {first : W} {src : String} {strict : Bool} :
    Test262.ProxyAssignments.Pass cmp strict src ↔ Accepted sys first Test262.ProxyAssignments.lexAll
      Test262.ProxyAssignments.parse strict src (Checked cmp) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,ss,lex,parse,completed⟩ => ⟨ts,ss,lex,parse,checked.mpr completed⟩,
    fun ⟨ts,ss,lex,parse,completed⟩ => ⟨ts,ss,lex,parse,checked.mp completed⟩⟩

end JsProof.JSCert.Registered.ProxyCopy
