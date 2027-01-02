import JModelJSONRawCall
import JModelJSONSeries
import Test262JSONRawBrand

/-!
Brand tests follow the registry, even for an ordinary copy with the
same data key. The instruction records the actual boolean. Agreement
with the syntax tag and coherence at the next step are derived from
the input state, starting with the empty registry.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONRawBrandFile
open Test262 JSONRawBrand Objects
open Objects.JSONRaw (isRaw Coherent)
open GeneratorMeta (V)
open AsyncMachine (Ends)
open Flow.Linear (Code)

def ordinary (o : Object) : Code Objects.JSONRaw.State ObjectId :=
  .action (fun s => some (s.allocate o)) "ordinary object allocation"

inductive Read (s : Objects.JSONRaw.State) : JSONRawBrand.Expr → V → Objects.JSONRaw.State → Prop where
  | plain : Read s (.input (.plain d)) (.primitive d) s
  | number : Ends (IsolatedRead.demand (JSONDecimal.convert x)) () n () →
      Read s (.input (.number x)) (.primitive (.number n)) s
  | symbol : Read s (.input (.symbol description)) (.symbol sym) s
  | empty : Ends (ordinary (literal array)) s i t → Read s (.input (.empty array)) (.object i) t
  | copy : Ends (ordinary (duplicate xs)) s i t → Read s (.copy xs) (.object i) t
  | raw : JSONRawCall.Call s arg (.made i t) → Read s (.raw arg) (.object i) t

theorem allocated {s o i t} : Ends (ordinary o) s i t ↔ s.allocate o = (i,t) := by
  rw [ordinary,ImmutableMachine.action,Option.some.injEq]

theorem read {s e v t} : Read s e v t ↔ Computed s e v t := by
  constructor
  · intro h
    cases h with
    | plain => exact .plain
    | number d =>
      rw [IsolatedRead.trace,IsolatedRead.asked] at d
      exact .number (JSONDecimal.convert_iff.mp d)
    | symbol => exact .symbol
    | empty d => exact .empty (allocated.mp d)
    | copy d => exact .copy (allocated.mp d)
    | raw d => exact .raw (JSONRawCall.call.mp d)
  · intro h
    cases h with
    | plain => exact .plain
    | number d =>
      exact .number (by rw [IsolatedRead.trace,IsolatedRead.asked]; exact JSONDecimal.convert_iff.mpr d)
    | symbol => exact .symbol
    | empty d => exact .empty (allocated.mpr d)
    | copy d => exact .copy (allocated.mpr d)
    | raw d => exact .raw (JSONRawCall.call.mpr d)

def Move (a : Assertion) (s t : Objects.JSONRaw.State) :=
  ∃ v, Read s a.expr v t ∧ isRaw t v = a.expect

theorem sound {s a t} (valid : Coherent s) (ran : Move a s t) : JSONRawBrand.Step s a t := by
  obtain ⟨v,run,got⟩ := ran
  have done := read.mp run
  obtain ⟨same,coherent⟩ := exact_brand valid done
  exact ⟨v,done,got,same.symm.trans got,coherent⟩

theorem copy {s xs t} (valid : Coherent s) (ran : Move ⟨.copy xs,true⟩ s t) : False := by
  obtain ⟨_,_,_,tag,_⟩ := sound valid ran
  cases tag

theorem sequence {s xs t} (valid : Coherent s) :
    JSONSeries.Trace Move s xs t ↔ Sequence s xs t := by
  constructor
  · intro h
    induction h with
    | done => exact .nil valid
    | step first _ rest =>
      have ok := sound valid first
      refine .cons ok (rest ?_)
      obtain ⟨_,_,_,_,after⟩ := ok
      exact after
  · intro h
    clear valid
    induction h with
    | nil => exact .done
    | cons first _ rest =>
      obtain ⟨v,expr,got,_,_⟩ := first
      exact .step ⟨v,read.mpr expr,got⟩ rest

def Evidence (p : JSONRawBrand.Program) := JSONSeries.Covered Move Test262.JSONRaw.initial p

theorem evidence_iff {p} : Evidence p ↔ Verified p :=
  exists_congr fun _ => sequence (Objects.JSONRaw.empty _)

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONRawBrand.Pass strict src ↔ Accepted sys s JSONRawBrand.lexAll JSONRawBrand.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,evidence_iff.mp d⟩⟩

end JsProof.JSCert.Registered.JSONRawBrandFile
