import JModelCallbackSegment
import Test262ArrayPrepare

/-!
A missing argument binding fails before the callback method begins.
An invalid callback instead completes the method with TypeError,
after the profile's possibly observable length access and zero visits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.CallbackPrepare
open Test262 CallbackSegment Test262.ArrayPrepare
open IteratorCells (Memory)
open IteratorCells.Id (global source)
open GeneratorMeta (key num flag)
open ArrayThis (methodName methodId)

def Ready : ArrayPrepare.Program → Memory → Prop
  | .unresolved n m,z =>
    ∃ o, Objects.Arrays.Constructs prototype [num n] (some o) ∧
      let h := absentRealm m o
      available m h source = true ∧ unbound h ∧
      freshError z (exception referenceProto h).1 referenceProto = true ∧
      z = (exception referenceProto h).2 ∧
      Objects.Get IteratorCells.invoke h source (key (methodName m)) (.object source)
        h.nodes.length (.normal (.object methodId),h) ∧
      ∀ strict, Objects.Compound.Env.Resolves (context strict) h scope (.normal none,h) ∧
        Objects.Compound.Env.read (context strict) h none =
          some (.throwValue (exception referenceProto h).1,z)
  | .ordinary c,z =>
    c.lookup = true ∧ ∃ tr,
      Bounded (ops c) c.initial c.request 8 tr ∧ c.check tr = true ∧ z = tr.heap ∧
      (∀ v, c.goal = .invalid v → tr.result = .typeError ∧ tr.events = [] ∧
        Objects.Get IteratorCells.invoke z global (key "accessed") (.object global)
          z.nodes.length (.normal (flag v),z)) ∧
      (c.checksFlags = true →
        Objects.Get IteratorCells.invoke z global c.firstKey (.object global)
          z.nodes.length (.normal (flag true),z) ∧
        Objects.Get IteratorCells.invoke z global c.secondKey (.object global)
          z.nodes.length (.normal (flag true),z))

theorem ready_iff {p : ArrayPrepare.Program} {z : Memory} : Ready p z ↔ Complete p z := by
  cases p with
  | unresolved n m =>
    constructor
    · rintro ⟨o,made,found,absent,seen,finish,_⟩
      exact ⟨o,made,found,absent,seen,finish⟩
    · rintro ⟨o,made,found,absent,seen,rfl⟩
      exact ⟨o,made,found,absent,seen,rfl,installed_get found,
        fun strict => unresolved_read _ strict absent⟩
  | ordinary c =>
    constructor
    · rintro ⟨found,tr,run,seen,finish,_⟩
      exact ⟨found,tr,(bounded_iff.mp run).1,(bounded_iff.mp run).2,seen,finish⟩
    · intro executed
      obtain ⟨found,tr,run,size,seen,finish⟩ := (show Executed c z from executed)
      refine ⟨found,tr,bounded_iff.mpr ⟨run,size⟩,seen,finish,?_,both_observed executed⟩
      intro v goal
      obtain ⟨failed,access⟩ := caught_before_callback (p := c) executed goal
      have same := run.deterministic failed
      exact ⟨congrArg Objects.ArrayCallback.Trail.result same,
        congrArg Objects.ArrayCallback.Trail.events same,access⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {helper mode : Bool} {src : String} :
    Pass helper mode src ↔ Accepted sys s lexAll parse mode src (fun p =>
      helper = false ∧ ∃ z, Ready p z) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => ready_iff.symm

end JsProof.JSCert.Registered.CallbackPrepare
