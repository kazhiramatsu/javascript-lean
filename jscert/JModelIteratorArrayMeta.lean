import JModelIteratorMetaTrial
import Test262IteratorArrayMeta

/-!
Array.prototype.values and the symbol key must resolve to the same method before mutation. Constructor rejection runs both the reflective test and the direct new expression at arbitrary argument counters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ArrayIteratorClient
open Test262 Objects AsyncMachine
open GeneratorMeta (V key flag num Probe World)
open Flow.Linear (Code effect insist fetch)

open IteratorReflection (probe probed reject reject_iff)
open IteratorArrayMeta (Site packed arrayWorld method attempt)
open IteratorIndexed (base arrayProto)
open IteratorObjects (iteratorKey nextKey)

def initial : IteratorArrayMeta.Program → World
  | .property s _ => s.realm
  | .constructor _ => packed arrayWorld .ctor

def found (h : World) : Site → Bool
  | .symbol => decide (h.data arrayProto iteratorKey = some (.object base.valuesId) ∧
      h.data arrayProto (key "values") = some (.object base.valuesId))
  | _ => decide (h.data base.owner nextKey = some (.object base.nextId))

def code (now : Values.Number) (n : Nat) : IteratorArrayMeta.Program → Code World Unit
  | .property s q => .read fun h => insist (found h s) (probe s.owner s.field q)
  | .constructor b => .read fun h => insist (found h .symbol) (IteratorReflection.reject method attempt b now n)

theorem resolved (s : Site) : found s.realm s = true := by
  cases s <;> rfl

variable {now : Values.Number} {n : Nat} {p : IteratorArrayMeta.Program} {t : World}

theorem executed :
    Ends (code now n p) (initial p) () t ↔ IteratorArrayMeta.Complete t p := by
  cases p with
  | property s q =>
    rw [code,initial,relation,Flow.Runs.read_iff,resolved,← relation,checked]
    rw [← IteratorArrayMeta.run_iff,IteratorArrayMeta.Program.run,IteratorArrayMeta.inspect]
    exact ⟨fun h => probed.mp h.2,fun h => ⟨rfl,probed.mpr h⟩⟩
  | constructor b =>
    rw [code,initial,relation,Flow.Runs.read_iff,← relation,checked,reject_iff,
      IteratorArrayMeta.Complete]
    constructor
    · rintro ⟨_,probe,_,rfl⟩
      exact ⟨rfl,IteratorArrayMeta.resolved,probe,IteratorArrayMeta.rejects.2.2⟩
    · rintro ⟨rfl,_,probe,all⟩
      exact ⟨rfl,probe,all now n,rfl⟩

def Tested (helpers : Bool) (now : Values.Number) (n : Nat) (p : IteratorArrayMeta.Program) :=
  p.helper = helpers ∧ ∃ t, Ends (code now n p) (initial p) () t

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String}
    {helpers strict : Bool} :
    IteratorArrayMeta.Pass helpers strict src ↔
    Accepted sys w IteratorArrayMeta.lexAll IteratorArrayMeta.parse strict src
      (Tested helpers now n) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ => executed.symm)))

end JsProof.JSCert.Registered.ArrayIteratorClient
