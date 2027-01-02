import JSourceNestedSource

/-!
The ordinary launch allocates functions in source order. Nested evaluation
allocates them in reverse order. The answer, the initial records and the
final allocation counter agree. No equality of the fresh cells is used.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Nested
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
open Script.Global (Expression)
variable {cx : Ctx} {p : Package} {out : Out} {e : E .t_expr}
  {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

def Matches (cfg : Input) (st : St) (cx : Ctx) (texts : List String)
    (s t : Flow.World) (q : Flow.Reply) :=
  ∃ after y, Executes cfg st cx texts after y ∧ q = .ok y ∧ t = s

theorem Evaluated.matches_iff (h : Evaluated cfg st cx n ps x after)
    (parsed : parse texts = some ps) (s t : Flow.World) (q : Flow.Reply) :
    Matches cfg st cx texts s t q ↔ q = .ok (Pipe.apply ps x) ∧ t = s := by
  constructor
  · rintro ⟨post,y,ran,rfl,rfl⟩
    exact ⟨congrArg Except.ok ((h.exact parsed _ _).mp ran).2,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,(h.returns parsed).ran,rfl,rfl⟩

theorem flow_iff (cfg : Input) (entry : Entry st cx n x)
    (parsed : parse texts = some ps) (checked : Bool) (s t : Flow.World) (q : Flow.Reply) :
    Flow.Runs (Pipeline.machine ps checked) (Pipeline.run ps .undef x) s q t ↔
      Matches cfg st cx texts s t q := by
  obtain ⟨_,h⟩ := evaluate cfg entry (parse_iff.mp parsed).2
  exact (Pipeline.run_iff _ _ _ _ _ _ _).trans (h.matches_iff parsed _ _ _).symm

theorem executable (cfg : Input) (entry : Entry st cx n x)
    (parsed : parse texts = some ps) (s : Flow.World) :
    ∃ k, ∀ fuel ≥ k, ∀ q t, Pipeline.evaluate ps .undef x s fuel = .done q t ↔
      Matches cfg st cx texts s t q := by
  obtain ⟨k,ok⟩ := Pipeline.joint ps ps .undef x s
  refine ⟨k,fun fuel bound q t => ?_⟩
  rw [← flow_iff cfg entry parsed false,Pipeline.run_iff,(ok fuel bound).1]
  exact ⟨fun h => Flow.Attempt.done.inj h.symm,fun ⟨a,b⟩ => by rw [a,b]⟩

theorem launch (cfg : Input) (entry : Entry st cx n x)
    (parsed : parse texts = some ps) :
    ∃ (a b : St) (v : Flow.Val),
      Returns cfg st cx texts a v ∧ Pipeline.Finished cfg st texts Invoke.receiver x b v ∧
      Pipeline.Visible st.val a.val b.val ∧ a.val.atN 2 = b.val.atN 2 ∧
      ∀ caller y, (∃ t, Executes cfg st cx texts t y) ↔
        ∃ u, Pipeline.Executes cfg caller Invoke.receiver st texts x u y := by
  obtain ⟨source,names⟩ := parse_iff.mp parsed
  obtain ⟨a,h⟩ := evaluate cfg entry names
  have active : Pipe.Active st Invoke.receiver x :=
    ⟨entry.basis,Invoke.undefinedAt _,entry.argument⟩
  obtain ⟨b,other⟩ := Pipeline.finish cfg source active
  refine ⟨a,b,_,h.returns parsed,other,Pipeline.visible h.prior other.prior,?_,?_⟩
  · have endCounter := (other.counter _ entry.counter).counter
    rw [(Pipe.parse_iff _ _).mp source,List.length_map] at endCounter
    exact h.counter.counter.trans endCounter.symm
  · intro caller y
    constructor
    · rintro ⟨t,run⟩
      exact ⟨b,(other.exact caller b y).mpr ⟨rfl,((h.exact parsed _ _).mp run).2⟩⟩
    · rintro ⟨u,run⟩
      exact ⟨a,(h.exact parsed a y).mpr ⟨rfl,((other.exact caller _ _).mp run).2⟩⟩

end JsProof.JSCert.Source.Nested

#print axioms JsProof.JSCert.Source.Nested.Evaluated.matches_iff
#print axioms JsProof.JSCert.Source.Nested.flow_iff
#print axioms JsProof.JSCert.Source.Nested.executable
#print axioms JsProof.JSCert.Source.Nested.launch
