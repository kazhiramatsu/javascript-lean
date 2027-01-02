import FlowClassHomeReply

/-! The alias is resolved before the assertions. Two successful executions agree on replies and post-call heaps even if different fresh Symbol identifiers are supplied. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMethod.HomeFlow
open Objects
open StringHome
open Values (Datum Text)
open PrimitiveHome (key)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms isolate)
open BoxedMethod.MethodFlow (fire dispatches)
open BoxedBrand (Slots)
variable {h t : StringHome.World} {i j f : Nat} {r : Ref} {s : Text}
variable {a : Assertion} {xs ys : List Assertion} {events : List Reply} {p : Program}

def tests (r : Ref) (i : SymbolId) (xs : List Assertion) : Code (List Reply) :=
  (link r).bind fun _ => Flow.Events.compile (assertion r i) xs

def Trace (r : Ref) (i : SymbolId) (xs : List Assertion) (log : List Reply) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (tests r i xs) (world plain))
    (Flow.VM.start (.done log) (world plain))

theorem trace_iff : Trace r i xs events ↔ History r xs events := by
  rw [Trace,Flow.Linear.trace_iff,tests,sequence,linked_effect (linked plain none r)]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [←Flow.Linear.runs_iff,history_iff,and_iff_left rfl]

theorem append : Trace r i (xs ++ ys) events ↔
    ∃ first last, Trace r i xs first ∧ Trace r i ys last ∧ events = first ++ last := by
  constructor
  · intro run
    have all := (history_iff (i := i)).mpr ⟨trace_iff.mp run,show world plain = world plain from rfl⟩
    obtain ⟨first,_,last,head,tail,rfl⟩ := Flow.Events.append.mp all
    exact ⟨first,last,trace_iff.mpr (history_iff.mp head).1,
      trace_iff.mpr (history_iff.mp tail).1,rfl⟩
  rintro ⟨first,last,head,tail,rfl⟩
  have begin := (history_iff (i := i)).mpr ⟨trace_iff.mp head,show world plain = world plain from rfl⟩
  have endRun := (history_iff (i := i)).mpr ⟨trace_iff.mp tail,show world plain = world plain from rfl⟩
  exact trace_iff.mpr (history_iff.mp
    (Flow.Events.append.mpr ⟨_,_,_,begin,endRun,rfl⟩)).1

theorem unique {other} (a : Trace r i xs events) (b : Trace r j xs other) : events = other := by
  have first := Flow.Linear.trace_iff.mp a
  have last := Flow.Linear.trace_iff.mp ((trace_iff (i := i)).mpr (trace_iff.mp b))
  exact (Prod.mk.inj (Option.some.inj (first.symm.trans last))).1

end JsProof.Test262.StringMethod.HomeFlow
