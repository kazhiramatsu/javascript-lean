import Test262SmTypedReplaceRun

/-!
Run two distinct iterator traversals against the same immutable indices, carrying the fresh exception heap from user errors into the RangeError harness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedReplace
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


open SmSuperSpread (array Allocated Spread initial)
open SmTypedLoop (Loop zip unzip)

def approved (p : Program) := decide (p.shared ≤ 4096 ∧ p.fresh ≤ 4096) &&
  decide (drain (p.indices.map emit) = some ())

-- Both loops traverse the very same literal. The iterator result objects
-- and cursor are local projections and never escape into either body.
structure Traversed (p : Program) (i : Nat) (a : Store)
    (endState : Iteration.Indexed.World Unit) (mid t : World) : Prop where
  bounded : p.shared ≤ 4096 ∧ p.fresh ≤ 4096
  literal : Allocated initial (p.indices.map emit) i a
  iteration : Spread a i (p.indices.map emit).length (p.indices.map emit) endState
  shared : SmTypedHook.Begun p.shared
  first : Loop emit (fun x => Interrupted p.shared x.read) (SmSuperSpread.start a i)
    p.indices seed endState mid
  second : Loop emit (fun x => Rejected p.fresh p.replacement x.read) (SmSuperSpread.start a i)
    p.indices mid endState t
  after : Ready t

def Runs (p : Program) := ∃ i a z h t, Traversed p i a z h t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,SmTypedLoop.drain_iff]
  constructor
  · rintro ⟨small,i,a,z,made,reads⟩
    have shared := SmTypedHook.begun small.1
    obtain ⟨h,one,ready⟩ := interrupted_all shared seeded p.indices
    obtain ⟨t,two,done⟩ := rejected_all small.2 ready.1 p.replacement p.indices
    exact ⟨i,a,z,h,t,small,made,reads,shared,zip reads.steps one,zip reads.steps two,done⟩
  · rintro ⟨i,a,z,h,t,ran⟩
    exact ⟨ran.bounded,i,a,z,ran.literal,ran.iteration⟩

theorem Traversed.exact_count {p i a z h t} (ran : Traversed p i a z h t) :
    h.nodes.length = seed.nodes.length + p.indices.length ∧
    t.nodes.length = h.nodes.length + p.indices.length :=
  ⟨count_early (unzip ran.first).2,count_late (unzip ran.second).2⟩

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

end JsProof.Test262.SmTypedReplace
