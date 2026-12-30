import Test262TemporalConstructorInfinityGate

/-!
Run the prefix in order. Every step keeps the state produced by the preceding conversion. At the first infinity the numeric gate raises a fresh RangeError independently of the remaining continuation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorInfinity
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Live)
open TemporalLex (take word arrow string family Reader Tokens)
open TemporalInfinity (Sign mark)
open GeneratorMeta (ascii key V)
open NumberHook (Hook Log Base)
variable {S : Type} {w t u z : World S} {r : Realm} {sym : SymbolId} {f : Family}
variable {xs : List Arg} {x : Arg} {n : Nat} {es : Log} {p : Program} {row : Row}
variable {i j : ObjectId} {strict : Bool} {q : Hook} {s : Text} {sign : Sign}
variable {v : V} {vs : List V} {mon : Bool} {log : Log} {k : Nat}

def AtLimit (r : Realm) (u : World S) (sign : Sign) :=
  Increment.truncate sign.number = none ∧
  ∀ k, TemporalInfinity.gate r u sign.number k = TemporalInvalid.raiseRange r u

theorem blocked (r : Realm) (u : World S) (sign : Sign) : AtLimit r u sign := by
  constructor
  · rw [Increment.truncate,sign.notFinite]; rfl
  · intro k
    rw [TemporalInfinity.gate,sign.notFinite]; rfl

inductive Attempt (r : Realm) (sym : SymbolId) :
    World S → Log → List Arg → List V → World S → Log → Prop where
  | stop {a : Arg} {x : V} {tail : List Arg} {rest : List V} {sign : Sign}
      {w u : World S} {log : Log} :
      Fetched sym w log x (.primitive (.number sign.number)) u (log ++ a.effects) →
      a.item = some (.inf sign) → AtLimit r u sign →
      Attempt r sym w log (a::tail) (x::rest) u (log ++ a.effects)
  | next {a : Arg} {x : V} {tail : List Arg} {rest : List V} {w u t : World S}
      {log es : Log} :
      Fetched sym w log x a.result u (log ++ a.effects) → Continue a →
      Attempt r sym u (log ++ a.effects) tail rest t es →
      Attempt r sym w log (a::tail) (x::rest) t es

theorem scalar (hit : x.item = some (.inf sign)) :
    x.result = .primitive (.number sign.number) := by
  cases x with
  | calendar => cases hit
  | plain | observer => cases hit; rfl

theorem attempt (r : Realm) (ready : Usable sym w xs vs) (ok : xs.all Arg.exact = true)
    (first : Prefix xs es) (log : Log) :
    ∃ t, Attempt r sym w log xs vs t (log ++ es) ∧ w.extendsHeap t := by
  induction first generalizing w vs log with
  | @endAt a tail sign hit =>
    cases ready with
    | next head rest =>
      obtain ⟨u,apply,ext⟩ := accessed head log
      rw [scalar hit] at apply
      exact ⟨u,.stop apply hit (blocked _ _ _),ext⟩
  | prior before _ ih =>
    cases ready with
    | next head tail =>
      obtain ⟨u,apply,wu⟩ := accessed head log
      rw [List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨t,last,ut⟩ := ih (tail.keep wu) ok.2 (log ++ _)
      rw [← List.append_assoc]
      exact ⟨t,.next apply (proceeds ok.1 before) last,World.append wu ut⟩

end JsProof.Test262.TemporalConstructorInfinity
