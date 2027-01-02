import FlowTypedSubDetachCast
import FlowTypedSpeciesCreate

/-! The custom constructor allocates a receiver and records the
region argument list. Returning the fresh zero-length typed view
requires an exact argument match. A mismatch throws instead. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSubDetachComposition
open TypedSubDetach
open TypedSpecies (sourceBuffer outputBuffer resultId customId symbol)
open TypedSpeciesDefault (fresh)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Species (Arguments number)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine effect require)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedIntrinsic (dispatch dispatches)
variable {p : TypedSubDetach.Program} {e : Element} {f : Factory} {n : Nat}
  {v : V} {h t : Memory}
open Flow.TypedSpecies (Builder ImplementsBuilder)
open Flow.Linear (effect_of_implements sequence)
variable {args : Arguments} {out : Objects.Completion Witness}

def build (p : TypedSubDetach.Program) (e : Element) :
    Builder TypedSubDetach.State Empty Empty := fun ctor args =>
  require (ctor = customId) <|
    .read fun s =>
      let (id,m) := s.allocate {prototype:=some protoId}
      .write m <| .read fun x =>
        let log := x.extra.log ++ [.produce customId id args.values]
        .write {x with extra:={x.extra with log:=log}} <|
          if args.values = expected p e then .done (.normal (.object resultId))
          else .done (.throwValue TypedSpecies.error)

theorem builder (p : TypedSubDetach.Program) (e : Element) :
    ImplementsBuilder machine (engine p e) (build p e) := by
  intro ctor args s out t
  rw [build,Flow.Linear.require_iff]
  dsimp only [engine]
  by_cases ok : ctor = customId
  · rw [ite_eq_left ok,Flow.Runs.read_iff,Flow.Runs.write_iff,
      Flow.Runs.read_iff,Flow.Runs.write_iff]
    by_cases same : args.values = expected p e
    · rw [ite_eq_left same,ite_eq_left same,Flow.Runs.done_iff,Option.some.injEq,Prod.mk.injEq]
      exact ⟨And.right,fun hit => ⟨ok,hit⟩⟩
    · rw [ite_eq_right same,ite_eq_right same,Flow.Runs.done_iff,Option.some.injEq,Prod.mk.injEq]
      exact ⟨And.right,fun hit => ⟨ok,hit⟩⟩
  · rw [ite_eq_right ok]
    exact ⟨fun bad => False.elim (ok bad.1),fun bad => (nomatch bad)⟩

def produce (p : TypedSubDetach.Program) (e : Element) (cut : Objects.TypedArrays.Window.Span) :=
  Flow.TypedSpecies.produce (engine p e) (dispatch inert) (build p e) (sample e)
    (cut.arguments (sample e).view .subarray)

theorem produce_iff {cut : Objects.TypedArrays.Window.Span} :
    Trace (produce p e cut) h out t ↔ Objects.TypedArrays.Species.Produced (engine p e)
      (sample e) (cut.arguments (sample e).view .subarray) h (out,t) :=
  Flow.TypedSpecies.produced (dispatches inert) (builder p e)

def invoke (p : TypedSubDetach.Program) (e : Element) :=
  Flow.ObjectEffect.next (prepare p e) (produce p e)

theorem after_end (saved : Trace (prepare p e) initial (.normal (window p)) (detach initial)) :
    Trace (invoke p e) initial out t ↔ Trace (produce p e (window p)) (detach initial) out t := by
  rw [Trace,Flow.Linear.trace_iff] at saved
  rw [Trace,Trace,Flow.Linear.trace_iff,Flow.Linear.trace_iff,invoke,Flow.ObjectEffect.next,
    sequence,saved]
  exact Iff.rfl

end JsProof.Test262.TypedSubDetachComposition
