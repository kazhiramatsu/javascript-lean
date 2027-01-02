import FlowMachine

/-!
A normal statement completion may have no value. The last nonempty
completion survives through later empty statements. This combinator
supports arbitrary effectful plans, and a split passes both the state
and the accumulated value to the remaining statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.StatementList
open Flow
variable {A W Q R C : Type} {sys : System W Q R} {s t : W} {prior v : Option A}
  {step : C → Plan W Q R (Option A)} {x : C} {xs ys : List C}

def keep (prior next : Option A) := next.orElse (fun _ => prior)

def compile (step : C → Plan W Q R (Option A)) : List C → Option A → Plan W Q R (Option A)
  | [],prior => .done prior
  | x::xs,prior => (step x).bind fun v => compile step xs (keep prior v)

theorem nil : Runs sys (compile step [] prior) s v t ↔ prior = v ∧ s = t :=
  Runs.done_iff

theorem cons :
    Runs sys (compile step (x::xs) prior) s v t ↔
      ∃ value mid, Runs sys (step x) s value mid ∧
        Runs sys (compile step xs (keep prior value)) mid v t :=
  Runs.bind_iff

theorem append :
    Runs sys (compile step (xs ++ ys) prior) s v t ↔
    ∃ carry mid, Runs sys (compile step xs prior) s carry mid ∧
      Runs sys (compile step ys carry) mid v t := by
  induction xs generalizing prior s with
  | nil =>
    rw [List.nil_append]
    constructor
    · exact fun run => ⟨prior,s,.done,run⟩
    · rintro ⟨_,_,head,tail⟩
      obtain ⟨rfl,rfl⟩ := nil.mp head
      exact tail
  | cons x xs ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨a,u,first,rest⟩
      obtain ⟨b,w,mid,last⟩ := ih.mp rest
      exact ⟨b,w,cons.mpr ⟨a,u,first,mid⟩,last⟩
    · rintro ⟨b,w,head,last⟩
      obtain ⟨a,u,first,mid⟩ := cons.mp head
      exact ⟨a,u,first,ih.mpr ⟨b,w,mid,last⟩⟩

theorem replace_seed (run : Runs sys (compile step xs prior) s v t) (other : Option A) :
    ∃ last, v = keep prior last ∧ Runs sys (compile step xs other) s (keep other last) t := by
  induction xs generalizing s prior other with
  | nil =>
    obtain ⟨rfl,rfl⟩ := nil.mp run
    exact ⟨none,rfl,.done⟩
  | cons x xs ih =>
    obtain ⟨a,u,one,more⟩ := cons.mp run
    obtain ⟨last,eq,tail⟩ := ih more (keep other a)
    cases last with
    | none => exact ⟨a,eq,cons.mpr ⟨a,u,one,tail⟩⟩
    | some z => exact ⟨some z,eq,cons.mpr ⟨a,u,one,tail⟩⟩

theorem empty (run : Runs sys (compile step xs prior) s none t) :
    prior = none ∧ ∀ other, Runs sys (compile step xs other) s other t := by
  obtain ⟨last,eq,_⟩ := replace_seed run none
  constructor
  · cases last with
    | none => exact eq.symm
    | some => cases eq
  · intro other
    obtain ⟨last,eq,tail⟩ := replace_seed run other
    cases last with
    | none => exact tail
    | some => cases eq

theorem trace {exp : Expansion W Q R} :
    VM.Trace exp (VM.start (compile step (xs ++ ys) prior) s) (VM.start (.done v) t) ↔
    ∃ carry mid, VM.Trace exp (VM.start (compile step xs prior) s) (VM.start (.done carry) mid) ∧
      VM.Trace exp (VM.start (compile step ys carry) mid) (VM.start (.done v) t) := by
  rw [VM.execution_iff,append]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr VM.execution_iff.symm VM.execution_iff.symm

end JsProof.JSCert.Registered.StatementList
