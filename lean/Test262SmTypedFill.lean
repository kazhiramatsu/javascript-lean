import Test262SmTypedFillRun

/-!
Two disjoint array iterator projections surround one sequence of caught exceptions. The result includes the exact count of freshly allocated TypeErrors and a distinct timing trace for each callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedFill
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrays.Ranges (Ops)

open SmTypedLoop (Literal drain Visits Completed)
open SmTypedHook (Timing ops start last value)
open TryCatch (World)

def approved (p : Program) := p.early.ok && p.late.ok
def Runs (p : Program) := ∃ h t, p.early.Loop .early HarnessSelf.initial h ∧ p.late.Loop .late h t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨h,first⟩ := (checked_iff (d:=.early) SmIntrinsicError.initial).mp a
    obtain ⟨t,last⟩ := (checked_iff (d:=.late) first.2).mp b
    exact ⟨h,t,first,last⟩
  · rintro ⟨h,t,a,b⟩
    exact ⟨(checked_iff SmIntrinsicError.initial).mpr ⟨h,a⟩,(checked_iff a.2).mpr ⟨t,b⟩⟩

theorem count {p : Program} {h t} (a : p.early.Loop .early HarnessSelf.initial h)
    (b : p.late.Loop .late h t) :
    t.nodes.length = HarnessSelf.initial.nodes.length +
      p.early.lengths.length + p.late.lengths.length := by
  rw [visit_count (SmTypedLoop.completed_iff.mp b.1).2,
    visit_count (SmTypedLoop.completed_iff.mp a.1).2]

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmTypedFill
