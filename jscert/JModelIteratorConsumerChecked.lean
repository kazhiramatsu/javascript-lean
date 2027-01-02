import JModelIteratorConsumerStep

/-!
Checker acceptance characterizes a sequence with deterministic receiver allocation, from the fixed realm to the final input environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorConsumerVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorApply (Env)
open IteratorInputs (userNext)
open IteratorPlan (hidden iterProto)
open IteratorConsumer (Mode Receiver plain mapper)
open Keyed.Constructor (nextKey valueKey)
variable {fn : ObjectId} {cls : Option ObjectId} {v : V} {recv : Receiver}
variable {s u : IteratorApply.Env} {xs : List IteratorConsumer.Attempt}

theorem schedule_iff :
    Ends (schedule cls xs) s () u ↔ IteratorConsumer.run cls s xs = some u := by
  induction xs generalizing s with
  | nil => rw [relation,schedule,Flow.Series.empty,IteratorConsumer.run,Option.some.injEq]
  | cons a xs ih =>
    rw [relation,schedule,Flow.Series.cons]
    constructor
    · rintro ⟨mid,first,last⟩
      obtain ⟨v,t,input,recv,z,made,used,ok,rfl⟩ := step_iff.mp (relation.mpr first)
      rw [IteratorConsumer.run,IteratorApply.demand_iff.mp input]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [build_iff.mp made]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [consume_iff.mp used]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [ok]
      exact ih.mp (relation.mpr last)
    · intro run
      obtain ⟨⟨exit,t⟩,value,tail⟩ := Assign.bind_some_iff.mp run
      cases exit with
      | normal v =>
        obtain ⟨r,made,more⟩ := Assign.bind_some_iff.mp tail
        obtain ⟨⟨reply,z⟩,ran,tail⟩ := Assign.bind_some_iff.mp more
        cases reply with
        | typeError =>
          obtain ⟨_,checked,more⟩ := Assign.bind_some_iff.mp tail
          exact ⟨_,relation.mp (step_iff.mpr ⟨v,t,IteratorApply.demand_iff.mpr value,r,z,
            build_iff.mpr made,consume_iff.mpr ran,GeneratorMeta.guarded checked,rfl⟩),
            relation.mp (ih.mpr more)⟩
        | _ => cases tail
      | _ => cases tail

def Checked (p : IteratorConsumer.Program) : Prop :=
  ∃ cls h u, Ends (start p.mode) IteratorInputs.start cls h ∧
    Ends (schedule cls p.body) ⟨h,none,[]⟩ () u

theorem check_iff {p : IteratorConsumer.Program} :
    Checked p ↔ IteratorConsumer.check p = true := by
  constructor
  · rintro ⟨cls,h,u,boot,steps⟩
    have made := Flow.Linear.trace_iff.mp boot
    rw [start_eq] at made
    rw [IteratorConsumer.check,made,Option.bind_some]
    dsimp only
    rw [schedule_iff.mp steps]
    rfl
  · intro ok
    unfold IteratorConsumer.check at ok
    cases first : IteratorConsumer.start p.mode with
    | none => rw [first] at ok; cases ok
    | some z =>
      obtain ⟨cls,h⟩ := z
      rw [first,Option.bind_some] at ok
      dsimp only at ok
      cases result : IteratorConsumer.run cls ⟨h,none,[]⟩ p.body with
      | none => rw [result] at ok; cases ok
      | some u => exact ⟨cls,h,u,Flow.Linear.trace_iff.mpr ((start_eq p.mode).trans first),
          schedule_iff.mpr result⟩

end JsProof.JSCert.Registered.IteratorConsumerVM
