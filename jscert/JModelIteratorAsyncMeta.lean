import JModelIteratorMetaTrial
import Test262IteratorAsyncMeta

/-!
Array.fromAsync is inspected as a function in the ES2026 realm. These synchronous source forms inspect the method object or reject it as a constructor without calling its async body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncIteratorClient
open Test262 Objects AsyncMachine
open GeneratorMeta (V key flag num Probe World)
open Flow.Linear (Code effect insist fetch)

open IteratorReflection (probe probed reject_iff)
open IteratorAsyncMeta (start method attempt)
open IteratorMembers (asyncId arrayId)

def initial : IteratorAsyncMeta.Program → World
  | .property .. => IteratorAsyncMeta.start .property
  | .constructor => IteratorAsyncMeta.start .ctor

def found (h : World) :=
  decide (h.data arrayId (key "fromAsync") = some (.object asyncId)) &&
    (h.role asyncId).callable

def code (now : Values.Number) (n : Nat) (p : IteratorAsyncMeta.Program) : Code World Unit :=
  .read fun h => insist (found h) <|
    match p with
    | .property s q => probe s.owner s.field q
    | .constructor => IteratorReflection.reject method attempt false now n

theorem located (p : IteratorAsyncMeta.Program) : found (initial p) = true := by
  cases p <;> rfl

variable {now : Values.Number} {n : Nat} {p : IteratorAsyncMeta.Program} {t : World}

theorem executed :
    Ends (code now n p) (initial p) () t ↔ IteratorAsyncMeta.Complete t p := by
  rw [code.eq_def,relation,Flow.Runs.read_iff,located,← relation,checked]
  cases p with
  | property s q =>
    rw [← IteratorAsyncMeta.run_iff,IteratorAsyncMeta.Program.run,IteratorAsyncMeta.inspect]
    exact ⟨fun h => probed.mp h.2,fun h => ⟨rfl,probed.mpr h⟩⟩
  | constructor =>
    rw [initial,reject_iff,IteratorAsyncMeta.Complete]
    constructor
    · rintro ⟨_,probe,_,rfl⟩
      exact ⟨IteratorAsyncMeta.located _,probe,IteratorAsyncMeta.rejects.rejects,rfl⟩
    · rintro ⟨_,probe,runs,rfl⟩
      exact ⟨rfl,probe,runs now n,rfl⟩

def Tested (helpers : Bool) (now : Values.Number) (n : Nat) (p : IteratorAsyncMeta.Program) :=
  p.helper = helpers ∧ ∃ t, Ends (code now n p) (initial p) () t

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String}
    {helpers strict : Bool} :
    IteratorAsyncMeta.Pass helpers strict src ↔
    Accepted sys w IteratorAsyncMeta.lexAll IteratorAsyncMeta.parse strict src
      (Tested helpers now n) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun _ => executed.symm)))

end JsProof.JSCert.Registered.AsyncIteratorClient
