import Test262SmStrictShrinkObserve

/-!
Two calls in source order. The same out property survives the strict exception. Compare both receiver snapshots and retain the first receiver in the projection to prove the second call did not alias or mutate it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictShrink
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictArray (Seed Cells)
open TryCatch (World calls fetch property)
open Objects.Arrays

structure Trace where
  first : Change
  middle : World
  second : Change
  handled : World
  final : World

def run (p : Program) : Option Trace := do
  let a ← update p.seed p.loose.limit initial
  let u ← inspect a.id p.left a.after
  let b ← update p.seed p.tight.limit u
  let v ← catches b.after
  let w ← inspect b.id p.right v
  guard (decide (a.id ≠ b.id))
  let old ← a.after.node a.id
  guard (decide (w.node a.id = some old))
  pure ⟨a,u,b,v,w⟩

structure Sequence (p : Program) (tr : Trace) : Prop where
  first : Updated p.seed p.loose.limit initial tr.first
  normal : Ended false p.loose tr.first = .normal (Returned p.loose tr.first)
  left : Compared tr.first.id p.left tr.first.after tr.middle
  second : Updated p.seed p.tight.limit tr.middle tr.second
  abrupt : Ended true p.tight tr.second = .typeError
  caught : Caught tr.second.after tr.handled
  right : Compared tr.second.id p.right tr.handled tr.final
  separate : tr.first.id ≠ tr.second.id
  retained : ∃ o, tr.first.after.node tr.first.id = some o ∧ tr.final.node tr.first.id = some o

theorem sequence {p tr} (ok : run p = some tr) : Sequence p tr := by
  obtain ⟨a,one,ok⟩ := unpack ok
  obtain ⟨u,left,ok⟩ := unpack ok
  obtain ⟨b,two,ok⟩ := unpack ok
  obtain ⟨v,handler,ok⟩ := unpack ok
  obtain ⟨w,right,ok⟩ := unpack ok
  obtain ⟨_,sep,ok⟩ := unpack ok
  obtain ⟨old,before,ok⟩ := unpack ok
  obtain ⟨_,after,ok⟩ := unpack ok
  cases ok
  exact ⟨updated one,rfl,compared left,updated two,rfl,caught handler,compared right,
    of_decide_eq_true (guarded sep),old,before,of_decide_eq_true (guarded after)⟩

def approved (p : Program) := (run p).isSome
def Runs (p : Program) := ∃ t, run p = some t ∧ Sequence p t

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro h
    unfold approved at h
    cases r : run p with
    | none => rw [r] at h;cases h
    | some t => exact ⟨t,r,sequence r⟩
  · rintro ⟨t,r,_⟩;unfold approved;rw [r];rfl

theorem assignments {p tr} (ok : Sequence p tr) (m : SetLength.Methods TryCatch.State) :
    SetLength.Invoked m tr.first.id (.assign false (num p.loose.limit)) tr.first.before
      (.normal (num p.loose.limit),tr.first.after) ∧
    SetLength.Invoked m tr.second.id (.assign true (num p.tight.limit)) tr.second.before
      (.typeError,tr.second.after) :=
  ⟨(ok.first.both m).1,(ok.second.both m).2⟩

def Pass (strict : Bool) (source : String) :=
  strict = false ∧ ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) :
    Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    strict = false ∧ ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨mode,ts,p,spelling,read,checked⟩ := ok
  exact ⟨mode,ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmStrictShrink
