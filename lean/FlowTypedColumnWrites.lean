import FlowTypedColumnLane

/-!
The intermediate history is part of every split. A suffix starts at
the next element index, with the earlier writes already recorded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedColumnPlans
open Values Objects Flow.Linear
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory)
open TypedArrayResize (format)
open TypedArrayIndex (converted)
open ByteConversions (Column)
open TypedColumn (update Writes Built input witness image)
open DataViewFlow (Trace)
open DataViews (History Encoding Admits)
variable {i : Nat} {w : Witness} {le : Bool} {x y : Datum} {s t : History}
  {xs ys zs : Column} {e : Element} {f : Factory}


def writes (w : Witness) (le : Bool) (i : Nat) : Column → Code History Column
  | [] => .done []
  | x::xs => (lane w le i x).bind fun y =>
    (writes w le (i+1) xs).bind fun rest => .done (y::rest)

theorem zero : Trace (writes w le i []) s ys t ↔ ys = [] ∧ s = t := by
  rw [Trace,writes,Flow.VM.execution_iff]
  exact ⟨fun h => by cases h;exact ⟨rfl,rfl⟩,fun ⟨rfl,rfl⟩ => .done⟩

theorem step :
    Trace (writes w le i (x::xs)) s ys t ↔
      ∃ y mid rest, Trace (lane w le i x) s y mid ∧
        Trace (writes w le (i+1) xs) mid rest t ∧ ys = y::rest := by
  rw [Trace,writes,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨y,mid,first,tail⟩
    obtain ⟨rest,_,body,last⟩ := Flow.Runs.bind_iff.mp tail
    cases last
    exact ⟨y,mid,rest,Flow.VM.execution_iff.mpr first,Flow.VM.execution_iff.mpr body,rfl⟩
  · rintro ⟨y,mid,rest,first,body,rfl⟩
    exact ⟨y,mid,Flow.VM.execution_iff.mp first,Flow.Runs.bind_iff.mpr
      ⟨rest,_,Flow.VM.execution_iff.mp body,.done⟩⟩

theorem writes_iff :
    Trace (writes w le i xs) s ys t ↔ Writes w le i xs ys s t := by
  constructor
  · induction xs generalizing i s ys with
    | nil => intro ok; obtain ⟨rfl,rfl⟩ := zero.mp ok; exact .nil
    | cons x xs ih =>
      intro ok
      obtain ⟨_,_,_,one,rest,rfl⟩ := step.mp ok
      obtain ⟨_,_,_,conv,enc,dec,rfl⟩ := lane_iff.mp one
      exact .cons conv enc dec (ih rest)
  · intro h
    induction h with
    | nil => exact zero.mpr ⟨rfl,rfl⟩
    | cons conv enc dec _ ih =>
      exact step.mpr ⟨_,_,_,lane_iff.mpr ⟨_,_,_,conv,enc,dec,rfl⟩,ih,rfl⟩

theorem append :
    Trace (writes w le i (xs ++ zs)) s ys t ↔
      ∃ first mid last, Trace (writes w le i xs) s first mid ∧
        Trace (writes w le (i+xs.length) zs) mid last t ∧ ys = first ++ last := by
  induction xs generalizing i s ys with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro h; exact ⟨[],s,ys,zero.mpr ⟨rfl,rfl⟩,h,rfl⟩
    · rintro ⟨_,_,_,first,last,rfl⟩
      obtain ⟨rfl,rfl⟩ := zero.mp first
      exact last
  | cons x xs ih =>
    rw [List.cons_append,List.length_cons,← Nat.add_assoc, Nat.add_right_comm i xs.length 1]
    constructor
    · intro h
      obtain ⟨y,mid,_,one,tail,rfl⟩ := step.mp h
      obtain ⟨a,m,b,first,last,rfl⟩ := ih.mp tail
      exact ⟨y::a,m,b,step.mpr ⟨_,_,_,one,first,rfl⟩,last,rfl⟩
    · rintro ⟨_,_,_,first,last,rfl⟩
      obtain ⟨y,mid,_,one,tail,rfl⟩ := step.mp first
      exact step.mpr ⟨_,mid,_,one,ih.mpr ⟨_,_,_,tail,last,rfl⟩,rfl⟩

end JsProof.Test262.TypedColumnPlans
