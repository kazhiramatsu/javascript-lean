import FlowErrorString
import FlowControl
import FlowForwardContracts

/-!
Rules for a caught abrupt completion and an explicit error constructor.
The binding and the ambient stack refer to the actual post-state of
the protected statement. No evaluation budget occurs in these rules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Errors

variable {sys : Machine} {s u t : World} {m : Module} {body after : Action Unit}
  {v : Val} {name : Option String} {out : Exit Unit} {fault : Abrupt} {kind : ErrorKind}
  {h : Heap} {proto i j : Nat} {implicitMessage : Bool}

inductive NativeFault : Abrupt → ErrorKind → Prop where
  | typeError : NativeFault .typeError .typeError
  | rangeError : NativeFault .rangeError .range
  | referenceError : NativeFault .referenceError .reference
  | syntaxError : NativeFault .syntaxError .syntaxError

theorem native_iff (tag : NativeFault fault kind) (first : Runs sys body s (.error fault) u) :
    Runs sys (Act.handler m body name after) s out t ↔
      Runs sys (handle m kind name after) u out t := by
  rw [handler_eq,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,run,last⟩
    obtain ⟨rfl,rfl⟩ := run.deterministic first
    cases tag <;> exact last
  · intro ran
    refine ⟨_,_,first,?_⟩
    cases tag <;> exact ran

theorem binding_iff {x : String} (tag : NativeFault fault kind)
    (first : Runs sys body s (.error fault) u) :
    Runs sys (Act.handler m body (some x) after) s out t ↔
      Runs sys (Act.scope [⟨x,(.object u.heap.nodes.length : Val),true⟩] after)
        {u with heap := allocate u.heap (Module.errorProto m kind) true} out t := by
  rw [native_iff tag first,handle,Runs.read_iff,Runs.write_iff]

theorem discarded_iff (tag : NativeFault fault kind) (first : Runs sys body s (.error fault) u) :
    Runs sys (Act.handler m body none after) s out t ↔ Runs sys (Act.scope [] after) u out t :=
  native_iff tag first

theorem rethrow_iff (first : Runs sys body s (.error (.throwValue v)) u) :
    Runs sys (Act.handler m body name after) s out t ↔
      Runs sys (Act.scope (caughtFrame name v) after) u out t := by
  refine ⟨?_,first.caught⟩
  intro ran
  rw [handler_eq] at ran
  obtain ⟨_,_,run,last⟩ := Runs.bind_iff.mp ran
  obtain ⟨rfl,rfl⟩ := run.deterministic first
  exact last

theorem fresh (h : Heap) (p : Nat) (opaqueMessage : Bool) :
    h.node h.nodes.length = none ∧
    (allocate h p opaqueMessage).node h.nodes.length = some {prototype := some p} ∧
    errorAt (allocate h p opaqueMessage) h.nodes.length = some opaqueMessage := by
  refine ⟨h.allocate_fresh {},h.node_allocate _,?_⟩
  change List.lookup h.nodes.length ((h.nodes.length,opaqueMessage) :: h.extra.errors) = _
  rw [List.lookup,show (h.nodes.length == h.nodes.length) = true from decide_eq_true rfl]

theorem branded (h : Heap) (p : Nat) (opaqueMessage : Bool) :
    tagged (allocate h p opaqueMessage) (.object h.nodes.length) = true := by
  rw [tagged,(fresh h p opaqueMessage).2.2]
  rfl

theorem stable (h : Heap) (v : Val) (j : Nat) (o : Objects.Object) :
    tagged (h.setNode j o) v = tagged h v := by cases v <;> rfl

theorem preserves {o : Objects.Object} (node : h.node i = some o) :
    (allocate h proto implicitMessage).node i = some o :=
  Objects.Heap.allocate_preserves node _

theorem older (diff : j ≠ h.nodes.length) :
    errorAt (allocate h proto implicitMessage) j = errorAt h j := by
  change List.lookup j ((h.nodes.length,implicitMessage) :: h.extra.errors) = _
  rw [List.lookup]
  rw [show (j == h.nodes.length) = false from decide_eq_false diff]
  rfl

theorem constructor_iff {cs : Contracts} {args : List Val} {result : Reply} :
    Runs (guarded m cs) (.send (.invoke (Module.errorId m kind) v args)) s result t ↔
      ∃ u, Runs (guarded m cs)
        (construct m kind (Module.errorId m kind) args) ⟨s.heap,[[]],v⟩ result u ∧
        t = {s with heap := u.heap} := by
  exact Runs.native_iff (n := Module.methodTable.length + Module.functionTable.length + kind.offset)
    (name := kind.label) (op := .error kind) (by cases kind <;> rfl)

theorem first_conversion {args : List Val} (bad : Runs sys (message m i (args.headD .undef))
    s (.error fault) t) :
    Runs sys (fields m i args) s (.error fault) t ∧
      ∀ w, ¬Runs sys (message m i (args.headD .undef)) s (.ok ()) w := by
  refine ⟨bad.aborted,?_⟩
  intro w ran
  cases (bad.deterministic ran).1

end JsProof.Flow.Errors
