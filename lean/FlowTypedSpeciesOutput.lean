import FlowTypedSpeciesLoop

/-! Shared destination-producing callback traversal. The event log and
the produced values come from the same VM run on the actual bytes. A
map emits exactly one value per cell. Filter can emit fewer. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesComposition.Output
open TypedSpecies
open Objects (Heap Object Key Descriptor)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (Arguments Produced)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Linear (machine expansion effect fetch require)
open GeneratorMeta (V)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}
open Objects.ArrayCallback (Trail)
open TypedCallback (Log Call)
variable {u z : Loop}
open Flow.Callback
open ByteConversions (Column)
open Objects.ArrayCallback (Method Trail)
variable {F : Type} {body : Entry.Body Log F} {fn : F} {m : Method}
  {q : TypedCallback.Machine} {xs : Column}

abbrev Action (F : Type) := Flow.Linear.Pair.Combined Memory Loop
  (F × Profile.Call) Flow.Reply
abbrev stack (body : Entry.Body Log F) := Flow.plain
  (Flow.Linear.Pair.expand (S := Memory) (Entry.machine body).expand)

def size (m : Method) (cells n : Nat) :=
  if m = .map then n = cells else n ≤ cells

instance sizeDecision (m : Method) (cells n : Nat) : Decidable (size m cells n) := by
  unfold size
  exact inferInstance

def result (n : Nat) (m : Method) (answer : Objects.Completion V) (xs : Column) : Code Column :=
  require (answer = .normal (.object TypedCallback.sinkId)) <|
    require (size m n xs.length) (.done xs)

theorem result_iff {n : Nat} {answer : Objects.Completion V} {ys : Column} :
    Flow.Runs machine (result n m answer xs) h ys t ↔
      answer = .normal (.object TypedCallback.sinkId) ∧ xs = ys ∧ size m n ys.length ∧ h = t := by
  rw [result,Flow.Linear.require_iff,Flow.Linear.require_iff,Flow.Runs.done_iff]
  constructor
  · rintro ⟨hit,ok,rfl,same⟩; exact ⟨hit,rfl,ok,same⟩
  · rintro ⟨hit,rfl,ok,same⟩; exact ⟨hit,ok,rfl,same⟩

def emit (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Objects.DataViews.Bytes) (m : Method) (fn : F) (q : TypedCallback.Machine) :
    Action F Column :=
  .read fun prior => .write (prior.1,idle) <|
    (Flow.Linear.Pair.right (Flow.Callback.Typed.walk fn
      (TypedCallbackComposition.read a.base k f le mem) q q.loop.begin 0 q.length)).bind fun answer =>
        .read fun current =>
          .write (current.1,prior.2) (Flow.Linear.Pair.left
            (result a.cells.length m answer current.2.heap.extra.writes.reverse))

def Recorded (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Objects.DataViews.Bytes) (m : Method) (q : TypedCallback.Machine) (xs : Column) :=
  ∃ out, Objects.TypedArrays.Callback.Traversal q TypedCallback.initial q.loop.begin 0 out ∧
    out.result = .normal (.object TypedCallback.sinkId) ∧ out.heap.extra.writes.reverse = xs ∧
    size m a.cells.length xs.length ∧
    (∀ event ∈ out.events, event.index < a.cells.length ∧
      event.slot = .normal (some ((a.sample.snapshot k f le mem).value event.index)))

theorem emit_iff (ok : Flow.Callback.Typed.Supports body fn
    (TypedCallbackComposition.read a.base k f le mem) q) (len : q.length = a.cells.length) :
    Flow.Runs (stack body) (emit a k f le mem m fn q) (h,u) xs (t,z) ↔
    Recorded a k f le mem m q xs ∧ h = t ∧ u = z := by
  rw [emit,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Linear.Pair.right_then]
  constructor
  · rintro ⟨answer,s,walk,last⟩
    obtain ⟨done,restored⟩ := Flow.Linear.Pair.left_iff.mp
      (Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp last))
    obtain ⟨sink,written,size,same⟩ := result_iff.mp (Flow.Linear.runs_iff.mpr done)
    let out : Trail Log := ⟨answer,s.heap,s.log.reverse⟩
    have traversed := (Flow.Callback.Typed.trace_iff (out := out) ok).mp (by
      rw [Flow.Callback.Typed.Trace,Flow.VM.execution_iff]
      dsimp only [out]
      rw [List.reverse_reverse]
      exact walk)
    refine ⟨⟨out,traversed,sink,written,size,?_⟩,same,restored⟩
    intro event seen
    obtain ⟨heap,_,_,_,inside,got,rfl⟩ := Objects.TypedArrays.Callback.visited traversed seen
    have bound := Objects.TypedArrays.Callback.in_bounds inside
    cases got.symm.trans (ok.receiver heap _ bound).symm
    exact ⟨len ▸ bound,rfl⟩
  · rintro ⟨⟨out,steps,sink,written,size,_⟩,rfl,rfl⟩
    have ran := Flow.VM.execution_iff.mp ((Flow.Callback.Typed.trace_iff ok).mpr steps)
    exact ⟨_,_,ran,.read (.write (Flow.Linear.Pair.left_iff.mpr
      ⟨Flow.Linear.runs_iff.mp (result_iff.mpr ⟨sink,written,size,rfl⟩),rfl⟩))⟩

end JsProof.Test262.TypedSpeciesComposition.Output
