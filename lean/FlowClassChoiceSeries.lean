import FlowLinear

/-! Plans with one independent witness per instruction. A missing
    witness uses the deterministic fallback, so [] fixes every choice. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ChoiceSeries
open Linear (machine Code)
variable {W A P : Type} {f : P → A → Code W Unit} {fallback : P}
  {xs ys : List A} {h t : W} {p : List P} {x : A}

def plan (f : P → A → Code W Unit) (fallback : P) (p : List P) : List A → Code W Unit
  | [] => .done ()
  | a::as => (f (p.headD fallback) a).bind fun _ => plan f fallback p.tail as

def Trace (f : P → A → Code W Unit) (fallback : P) (p : List P) (h : W) (xs : List A) (t : W) :=
  VM.Trace Linear.expansion (VM.start (plan f fallback p xs) h) (VM.start (.done ()) t)

theorem empty : Trace f fallback p h [] t ↔ t = h := by
  rw [Trace,VM.execution_iff,plan]
  exact ⟨fun ok => by cases ok;rfl,fun eq => by cases eq;exact .done⟩

theorem cons : Trace f fallback p h (x::xs) t ↔
    ∃ u, Runs machine (f (p.headD fallback) x) h () u ∧ Trace f fallback p.tail u xs t := by
  rw [Trace,VM.execution_iff,plan,Runs.bind_iff]
  exact ⟨fun ⟨_,u,run,tail⟩ => ⟨u,run,VM.execution_iff.mpr tail⟩,
    fun ⟨u,run,tail⟩ => ⟨(),u,run,VM.execution_iff.mp tail⟩⟩

theorem append : Trace f fallback p h (xs ++ ys) t ↔
    ∃ u, Trace f fallback p h xs u ∧ Trace f fallback (p.drop xs.length) u ys t := by
  induction xs generalizing p h with
  | nil =>
    constructor
    · intro ok;exact ⟨h,empty.mpr rfl,ok⟩
    rintro ⟨_,first,last⟩
    cases empty.mp first
    exact last
  | cons a xs ih =>
    rw [List.cons_append,cons,List.length_cons]
    have shift : p.drop (xs.length + 1) = p.tail.drop xs.length := by
      cases p with
      | nil => exact (List.drop_nil ..).symm
      | cons => rfl
    rw [shift]
    constructor
    · rintro ⟨u,step,tail⟩
      obtain ⟨w,mid,rest⟩ := ih.mp tail
      exact ⟨w,cons.mpr ⟨u,step,mid⟩,rest⟩
    rintro ⟨w,mid,rest⟩
    obtain ⟨u,step,tail⟩ := cons.mp mid
    exact ⟨u,step,ih.mpr ⟨w,tail,rest⟩⟩

end JsProof.Flow.ChoiceSeries
