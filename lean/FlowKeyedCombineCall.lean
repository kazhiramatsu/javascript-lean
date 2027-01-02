import FlowKeyedCombineHooks

/-!
The loop tracks its own cursor. Publication allocates a fresh
ordinary result Set or returns a Boolean. The checked evaluator
uses 132 units of fuel. An unrestricted run may require more.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedCombineComposition
open Values Objects Flow.Linear KeyedCombine
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedCombine.State} {i j : ObjectId} {v : V} {n : Native}
  {c : Call} {e : KeyedCombine.Expr} {fuel : Nat} {cmd : Cmd}
  {xs ys : List Cmd} {p : KeyedCombine.Program} {strict helpers : Bool}


def publish : Keyed.Combine.Answer → Plan V
  | .truth b => .done (flag b)
  | .built entries => .read fun s =>
      let (i,h) := s.heap.allocate (Boxing.blank (KeyedTable.proto .set))
      .write (KeyedTable.State.save {s with heap := h} i .set entries) (.done (.object i))

theorem publish_eq (answer : Keyed.Combine.Answer) (s : KeyedCombine.State) :
    effect (publish answer) s = some (make s answer) := by cases answer <;> rfl

def compute (op : Keyed.Op) (fuel : Nat) (s : KeyedCombine.State) (n : Native) :=
  KeyedSet.loop (actions s n) op fuel (.start n.recd.size)

def operation (fuel : Nat) (c : Call) : Plan V :=
  .read fun s =>
  (isolate () (operands s c)).bind fun found =>
  (isolate () (get s found.1.1 found.1.2)).bind fun setup =>
  (isolate .closed (compute c.op fuel s setup.1)).bind fun result =>
    publish result.1

theorem operation_eq (s : KeyedCombine.State) (c : Call) :
    effect (operation 132 c) s = combine s c := by
  rw [operation,effect,Flow.Linear.sequence,isolate_eq,Query.result,operands_eq,combine]
  cases resolve s c with
  | none => rfl
  | some pair =>
    obtain ⟨i,j⟩ := pair
    dsimp only [Bind.bind,Option.bind,Option.map]
    rw [Flow.Linear.sequence,isolate_eq,Query.result,get_eq]
    cases native s i j with
    | none => rfl
    | some n =>
      dsimp only [Bind.bind,Option.bind,Option.map]
      rw [Flow.Linear.sequence,isolate_eq,compute,KeyedSet.loop_eq (hooks s n)]
      cases Keyed.Combine.run (nativeHooks s n) c.op 132 .closed (.start n.recd.size) with
      | none => rfl
      | some pair => exact publish_eq ..

theorem operation_iff :
    Trace (operation fuel c) s v t ↔
      ∃ i j n result last, Resolved s c i j ∧ Prepared s i j n ∧
      Trace (compute c.op fuel s n) .closed result last ∧ make s result = (v,t) := by
  rw [operation,Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨i,j⟩,⟨⟩⟩,u,first,rest⟩
    obtain ⟨found,rfl⟩ := isolate_iff.mp first
    obtain ⟨⟨n,⟨⟩⟩,w,second,tail⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨made,rfl⟩ := isolate_iff.mp second
    obtain ⟨⟨answer,last⟩,q,third,ran⟩ := Flow.Runs.bind_iff.mp tail
    obtain ⟨closed,rfl⟩ := isolate_iff.mp third
    rw [runs_iff,publish_eq,Option.some.injEq] at ran
    refine ⟨i,j,n,answer,last,resolve_iff.mp ?_,get_iff.mp (Flow.VM.execution_iff.mpr made),
      Flow.VM.execution_iff.mpr closed,ran⟩
    rw [← operands_eq,← Query.trace];exact Flow.VM.execution_iff.mpr found
  · rintro ⟨i,j,n,answer,last,found,setup,ran,published⟩
    have got : Trace (operands s c) () (i,j) () := by
      rw [Trace,Query.trace,operands_eq,resolve_iff];exact found
    refine ⟨((i,j),()),s,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp got,rfl⟩,
      Flow.Runs.bind_iff.mpr ⟨(n,()),s,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (get_iff.mpr setup),rfl⟩,
        Flow.Runs.bind_iff.mpr ⟨(answer,last),s,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ran,rfl⟩,?_⟩⟩⟩
    rw [runs_iff,publish_eq,Option.some.injEq];exact published

theorem operation_sound (ran : Trace (operation fuel c) s v t) : Combined s c v t := by
  obtain ⟨i,j,n,answer,last,found,setup,done,published⟩ := operation_iff.mp ran
  exact ⟨i,j,n,answer,last,found,setup,KeyedSet.sound (hooks s n) done,published⟩

theorem operation_complete (proof : Combined s c v t) :
    Enough fun f => Trace (operation f c) s v t := by
  obtain ⟨i,j,n,answer,last,found,setup,done,published⟩ := proof
  exact (KeyedSet.complete (hooks s n) done).map fun _ ran =>
    operation_iff.mpr ⟨i,j,n,answer,last,found,setup,ran,published⟩

end JsProof.Test262.KeyedCombineComposition
