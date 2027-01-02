import JModelAssignArrayWindow

/-! Carry the request inversion through each assignment occurrence
selected by parsed syntax. An array comparison selects an actual
post-call object and checks every index as well as its length. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayTransfer
open Objects (Heap Object ObjectId Descriptor Key)
open Objects.Assign (program lengthKey indexKey)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Flow.PropertyTransfer (Handler Handles)
open Test262.ArrayAssignments (V Realm isArray named methods)
variable {i : ObjectId} {h u t : Realm} {k : Key} {v : V}
open Test262.ArrayAssignments (Input Statement Use initial Literal)
open TransferVM (Walk)
variable {items xs ys : List Statement} {args : List Input} {use : Use}

abbrev Trace := Walk command

theorem trace_iff : Trace h items t ↔ Test262.ArrayAssignments.Sequence h items t :=
  (Flow.Linear.Commands.series_trace (walk:=Test262.ArrayAssignments.execute) command_effect
    (fun _ => rfl) (fun _ _ _ => rfl) items).trans (Test262.ArrayAssignments.execute_iff h items t)

def Visit (h : Realm) (xs : List Statement) (args : List Input) (use : Use)
    (ys : List Statement) (t : Realm) :=
  ∃ before i vs ready out after, Trace h xs before ∧
    Runs machine (prepare args) before (i,vs) ready ∧ isArray ready i = true ∧
    TransferVM.History port methods ready (.object i) vs out ∧ Writes ready i vs out ∧
    use.consume out = some after ∧ Trace after ys t ∧
    ∀ v, out.result = .normal v → v = .object i

theorem at_call : Trace h (xs ++ .invoke args use :: ys) t ↔ Visit h xs args use ys t := by
  rw [Trace,TransferVM.splice]
  constructor
  · rintro ⟨before,after,past,run,last⟩
    obtain ⟨i,vs,ready,out,made,mark,seen,used,normal⟩ := invocation.mp run
    exact ⟨_,_,_,_,_,_,past,made,mark,seen,writes mark seen,used,last,normal⟩
  · rintro ⟨before,i,vs,ready,out,after,past,made,mark,seen,_,used,last,normal⟩
    exact ⟨_,_,past,invocation.mpr ⟨_,_,_,_,made,mark,seen,used,normal⟩,last⟩

theorem at_compare {name values} (tr : Trace h (xs ++ .compare name values :: ys) t) :
    ∃ u i o, Trace h xs u ∧ named u name = some i ∧ isArray u i = true ∧ u.node i = some o ∧
      Test262.ArrayAssignments.read o lengthKey =
        some (.primitive (.number (Values.Number.ofNat values.length))) ∧
      Test262.ArrayAssignments.Matches o 0 values ∧ Trace u ys t := by
  obtain ⟨u,b,past,run,last⟩ := TransferVM.splice.mp tr
  obtain ⟨rfl,i,o,name,mark,node,size,slots⟩ := Test262.ArrayAssignments.Performs.compared
    ((Test262.ArrayAssignments.step_iff _ _ _).mp ((exact_run (command_effect _ _)).mp run))
  exact ⟨_,_,_,past,name,mark,node,size,slots,last⟩

def Checked (ss : List Statement) :=
  ss ≠ [] ∧ ss.any Statement.invokes = true ∧ ss.any Statement.asserts = true ∧
    ∃ t xs args use ys, ss = xs ++ .invoke args use :: ys ∧ Visit initial xs args use ys t

theorem checked :
    Checked items ↔ items ≠ [] ∧ Test262.ArrayAssignments.Completes items := by
  constructor
  · rintro ⟨ne,inv,assertion,t,xs,args,use,ys,rfl,visit⟩
    exact ⟨ne,inv,assertion,_,trace_iff.mp (at_call.mpr visit)⟩
  · rintro ⟨ne,inv,assertion,t,run⟩
    obtain ⟨xs,s,ys,rfl,hit⟩ := TransferVM.position inv
    cases s <;> try cases hit
    exact ⟨ne,inv,assertion,_,_,_,_,_,rfl,at_call.mp (trace_iff.mpr run)⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {first : W} {src : String} {strict : Bool} :
    Test262.ArrayAssignments.Pass strict src ↔ Accepted sys first Test262.ArrayAssignments.lexAll
      Test262.ArrayAssignments.parse strict src Checked := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,ss,lex,parse,completed⟩ => ⟨ts,ss,lex,parse,checked.mpr completed⟩,
    fun ⟨ts,ss,lex,parse,completed⟩ => ⟨ts,ss,lex,parse,checked.mp completed⟩⟩

end JsProof.JSCert.Registered.ArrayTransfer
