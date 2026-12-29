import Test262ArrayShortenCopy

/-!
The work bound is a refusal boundary. Successful checks derive
a complete copyWithin execution, including the cached pre-conversion
size, and the assertion at every index of the final array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayShorten
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding finish)
open Assign (lengthKey indexKey)
open Arrays (maxLength)
open CountedLoop (value)
open Arrays.Shorten (Row cell seed resize)

def trial (s : Fixture) (t : Trial) : Bool :=
  t.allowed && decide ((plan s t).work ≤ 32) &&
    match ArrayRange.perform (ops s) (shorter s (initial s t)) (plan s t).script with
    | some (.normal (),h) => agree h.extra (t.expectedRow s)
    | _ => false

structure PassedTrial (s : Fixture) (t : Trial) : Prop where
  expected : t.Prepared s (t.expectedRow s)
  callback : Conversion.Exotic.FromObject (conversion s) 0 (initial s t) 1 (some .number)
      (.normal (value s.start),shorter s (initial s t))
  cached : ArrayRange.prepare (ops s) (initial s t) (request t) =
      some (.normal (plan s t),shorter s (initial s t))
  returned : ∃ h : Memory, ArrayRange.Executes (ops s) (initial s t) (request t)
      (.normal (.object 0),h) (plan s t).work ∧ Matches h.extra (t.expectedRow s)

theorem checked {s : Fixture} {t : Trial} (bounds : s.Valid) (ok : trial s t = true) :
    PassedTrial s t := by
  rw [trial,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨allowed,_⟩,result⟩ := ok
  have ref := Trial.prepared allowed s
  have cache := saved bounds ref.2.1
  refine ⟨ref,coerces s t,cache,?_⟩
  cases run : ArrayRange.perform (ops s) (shorter s (initial s t)) (plan s t).script with
  | none => rw [run] at result; cases result
  | some out =>
    rw [run] at result
    obtain ⟨c,h⟩ := out
    cases c with
    | normal u =>
      cases u
      refine ⟨h,?_,agrees result⟩
      rw [← ArrayRange.work_exact]
      exact ArrayRange.Executes.ready cache (ArrayRange.perform_iff.mp run)
    | _ => cases result

def verify (p : Program) :=
  decide (p.setup.count ≤ maxLength ∧ p.setup.short ≤ p.setup.size ∧ p.setup.start ≤ maxLength) &&
    p.trials.all (trial p.setup)

def Passed (p : Program) :=
  p.setup.Valid ∧
  Arrays.Shorten.Built p.setup.count p.setup.count (seed p.setup.size) ∧
  CountedLoop.compare p.setup.count p.setup.count = false ∧
  ∀ t ∈ p.trials, PassedTrial p.setup t

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Values.checked_all] at ok
  have bounds := of_decide_eq_true ok.1
  obtain ⟨built,last⟩ := Arrays.Shorten.build bounds.1
  exact ⟨bounds,built,last,fun t h => checked bounds (ok.2 t h)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩
end JsProof.Test262.ArrayShorten
