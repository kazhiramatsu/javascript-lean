import Test262UsingOrderStart

/-!
Evaluate either expression before running the following statements. In a worker the first reaction resumes await undefined, then completion of the worker releases the asyncTest observer. Both edges share one promise store, even across the intervening assignment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingSyntax
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)


open ResourceQueue (resolved subscribe settle run Drained)
abbrev Queue := ResourceQueue.State

def checkpoint (a : Bool) (h : World) : Option Queue := do
  if !a then return {world:=h}
  let (i,u) ← resolved {world:=h}
  let s ← subscribe u i .observe
  let t ← subscribe s 0 .observe
  let v ← run 1 t
  guard (v.executed = [.observe])
  guard (v.finished = some ResourcePromise.success)
  return {v with finished:=none}

def Resumed (a : Bool) (h : World) (q : Queue) : Prop :=
  if a then ∃ i u s t v, resolved {world:=h} = some (i,u) ∧ subscribe u i .observe = some s ∧
    subscribe s 0 .observe = some t ∧ Drained t v ∧ v.executed = [.observe] ∧
    v.finished = some ResourcePromise.success ∧ q = {v with finished:=none}
  else q = {world:=h}

theorem resumed {a h q} (ok : checkpoint a h = some q) : Resumed a h q := by
  cases a with
  | false => exact (Option.some.inj ok).symm
  | true =>
    rw [checkpoint] at ok
    dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure] at ok
    obtain ⟨⟨i,u⟩,initial,rest⟩ := unpack ok
    obtain ⟨s,first,rest⟩ := unpack rest
    obtain ⟨t,second,rest⟩ := unpack rest
    obtain ⟨v,jobs,rest⟩ := unpack rest
    obtain ⟨_,ran,rest⟩ := unpack rest
    obtain ⟨_,finished,last⟩ := unpack rest
    exact ⟨i,u,s,t,v,initial,first,second,ResourceQueue.drained jobs,
      gate.mp ran,gate.mp finished,
      (Option.some.inj last).symm⟩

def release (a : Bool) (q : Queue) (h : World) : Option Queue := do
  if !a then return {q with world:=h}
  let v ← settle {q with world:=h} 0
  let z ← run 1 v
  guard (z.executed = [.observe,.observe])
  guard (z.finished = some ResourcePromise.success)
  guard z.jobs.unhandled.isEmpty
  return z

def Released (a : Bool) (q : Queue) (h : World) (z : Queue) : Prop :=
  if a then ∃ v, settle {q with world:=h} 0 = some v ∧ Drained v z ∧
    z.executed = [.observe,.observe] ∧ z.finished = some ResourcePromise.success ∧
    z.jobs.unhandled = []
  else z = {q with world:=h}

theorem released {a q h z} (ok : release a q h = some z) : Released a q h z := by
  cases a with
  | false => exact (Option.some.inj ok).symm
  | true =>
    rw [release] at ok
    dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure] at ok
    obtain ⟨v,one,rest⟩ := unpack ok
    obtain ⟨u,ran,rest⟩ := unpack rest
    obtain ⟨_,ts,rest⟩ := unpack rest
    obtain ⟨_,done,rest⟩ := unpack rest
    obtain ⟨_,yes,last⟩ := unpack rest
    cases last
    exact ⟨v,one,ResourceQueue.drained ran,gate.mp ts,
      gate.mp done,List.isEmpty_iff.mp (guarded yes)⟩

end JsProof.Test262.UsingSyntax
