import FlowKeyedValidBindings

/-!
Declarations precede the first test. The outer store retains its
lexical bindings while each independent receiver has private state.
The seen bit distinguishes a valid terminal script from declarations
without any observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedValidComposition
open Values Objects Flow.Linear
open Keyed (Table Registered)
open Keyed.RoundTrip (Action)
open KeyedGate (Trace)
variable {reg : Registered} {id : ObjectId} {kind : Keyed.Kind}
  {xs ys : Table} {q : Action} {qs more : List Action}
open KeyedValid
open KeyedValid.Segments (Test Observes Item)
open KeyedValid.Compact (Piece)
open GeneratorMeta (V)
variable {test : Segments.Test} {v : V} {choose : Choices} {g : KeyedValid.Scope} {seen : Bool}
  {pieces tail : List Piece} {parts : List String} {strict : Bool}


abbrev State := Env × Bool

def command (choose : Choices) (p : Probe) : Item → Code State Unit
  | .gap => .done ()
  | .decl d => .read fun s =>
    Flow.Linear.require (s.2 = false) <|
    Flow.Linear.require (Realm.available d.name = true) <|
    Flow.Linear.require (lookup s.1 d.name = none) <|
    ask (init choose s.1 d.init) fun v => .write ((d.name,v)::s.1,false) (.done ())
  | .test b => .read fun s =>
    fetch (lookup s.1 b.input) fun v =>
    ask (trial p v b) fun _ => .write (s.1,true) (.done ())

variable {p : Probe} {d : KeyedValid.Declaration} {s t : State}

theorem declaration :
    Trace (command choose p (.decl d)) (values choose g,seen) () t ↔
      seen = false ∧ Realm.available d.name = true ∧ KeyedValid.read g d.name = none ∧
      ∃ v, Initialized choose g d.init v ∧ t = ((d.name,v)::values choose g,false) := by
  rw [Trace,Flow.VM.execution_iff,command,Flow.Runs.read_iff,require_iff,require_iff,
    require_iff,Flow.Linear.ask_iff,absent]
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  apply and_congr_right;intro _
  apply exists_congr;intro _
  rw [← init_iff,Flow.Runs.write_iff,Flow.Runs.done_iff]
  exact and_congr_right fun _ => ⟨fun eq => eq.2.symm,fun eq => ⟨rfl,eq.symm⟩⟩

theorem run_test :
    Trace (command choose p (.test test)) (values choose g,seen) () t ↔
      ∃ slot, KeyedValid.read g test.input = some slot ∧
        Trace (trial p (slot.value choose) test) () () () ∧ t = (values choose g,true) := by
  rw [Trace,Flow.VM.execution_iff,command,Flow.Runs.read_iff,← Flow.VM.execution_iff,← Trace,
    KeyedSchedule.fetch_iff]
  constructor
  · rintro ⟨v,hit,rest⟩
    obtain ⟨slot,got,rfl⟩ := lookup_iff.mp hit
    rw [Trace,Flow.VM.execution_iff,Flow.Linear.ask_iff] at rest
    obtain ⟨⟨⟩,ran,last⟩ := rest
    rw [Flow.Runs.write_iff,Flow.Runs.done_iff] at last
    exact ⟨_,got,ran,last.2.symm⟩
  · rintro ⟨slot,got,ran,rfl⟩
    refine ⟨_,lookup_iff.mpr ⟨_,got,rfl⟩,?_⟩
    rw [Trace,Flow.VM.execution_iff,Flow.Linear.ask_iff]
    exact ⟨(),ran,Flow.Runs.write_iff.mpr (Flow.Runs.done_iff.mpr ⟨rfl,rfl⟩)⟩

def scriptPlan (choose : Choices) (p : Probe) :=
  KeyedSchedule.schedule fun piece : Piece => command choose p piece.item

theorem append :
    Trace (scriptPlan choose p (pieces ++ tail)) s () t ↔
      ∃ mid, Trace (scriptPlan choose p pieces) s () mid ∧
        Trace (scriptPlan choose p tail) mid () t :=
  KeyedSchedule.append

theorem cons {piece : Piece} :
    Trace (scriptPlan choose p (piece::tail)) s () t ↔
      ∃ mid, Trace (command choose p piece.item) s () mid ∧
        Trace (scriptPlan choose p tail) mid () t := by
  change Trace ((command choose p piece.item).bind fun _ => scriptPlan choose p tail) s () t ↔ _
  exact KeyedSchedule.joined.trans ⟨fun ⟨⟨⟩,rest⟩ => rest,fun rest => ⟨(),rest⟩⟩

def Runs (choose : Choices) (g : KeyedValid.Scope) (seen : Bool) (pieces : List Piece) : Prop :=
  ∀ p : Probe, p.Good → ∃ env, Trace (scriptPlan choose p pieces) (values choose g,seen) () (env,true)

end JsProof.Test262.KeyedValidComposition
