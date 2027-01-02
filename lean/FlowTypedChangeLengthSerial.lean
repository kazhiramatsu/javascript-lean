import FlowTypedChangeLengthTrial

/-! Four shared accessor edits per concrete type. The series starts on
the original prototype and passes the resulting object to the next row.
The two groups of five reads may start from any accumulated log. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeLengthComposition
open TypedChangeLength
open TypedArrayFamily (Family Factory Features)
open Objects.TypedArrays (Element)
open GeneratorMeta (num)
open Flow.Linear (Code)
variable {e : Element} {f : Factory} {le : Bool}
  {n k : Nat} {r : TypedChange.Row} {op : TypedChange.Action}
open TypedSetSlotsComposition (put)
open Objects.Assign (lengthKey)
open TypedChangeComposition (Evaluated evaluated_iff)
variable {es : List Element}

def Five (n : Nat) :=
  ∀ t, ∃ v, DataViewFlow.Trace (reads 3 5) (heap n t) () (heap n v)

theorem five_iff : Five n ↔ ∀ t, ∃ v, Reads n 3 5 t v :=
  ⟨fun ok t => (exists_congr fun _ => reads_iff).mp (ok t),
   fun ok t => (exists_congr fun _ => reads_iff).mpr (ok t)⟩

def Cycle (r : TypedChange.Row) (e : Element) (le : Bool) (n : Nat) :=
  Evaluated r le .passthrough e ∧ Twice r e le ∧ Replaced r.op n 2 ∧
    Replaced r.op (n+1) 3 ∧ Five (n+2) ∧ Replaced r.op (n+2) 5 ∧
    Replaced r.op (n+3) 3 ∧ Five (n+4) ∧ r.expected.length = 3

theorem cycle_iff : Cycle r e le n ↔ Reuse r e le n := by
  rw [Cycle,evaluated_iff,twice_iff,replaced_iff,replaced_iff,five_iff,
    replaced_iff,replaced_iff,five_iff]
  exact ⟨fun ⟨a,b,c,d,g,h,i,j,k⟩ => ⟨a,b,c,d,g,h,i,j,k⟩,fun ok =>
    ⟨ok.entry,ok.repeated,ok.short,ok.first,ok.firstReads,ok.long,
      ok.last,ok.lastReads,ok.expected⟩⟩

def edits : Nat → List Element → List Nat
  | _,[] => []
  | n,_::rest => (n+1)::(n+2)::(n+3)::(n+4)::edits (n+4) rest

def stop : Nat → List Element → Nat
  | n,[] => n
  | n,_::rest => stop (n+4) rest

def schedule (n : Nat) (es : List Element) :=
  Flow.Series.compile (fun i => put lengthKey (fields i)) (edits n es)

def Rounds (r : TypedChange.Row) (le : Bool) : Nat → List Element → Prop
  | _,[] => True
  | n,e::rest => Cycle r e le n ∧ Rounds r le (n+4) rest

theorem timeline (h : Rounds r le n es) :
    DataViewFlow.Trace (schedule n es) (shared n) () (shared (stop n es)) := by
  apply Flow.VM.execution_iff.mpr
  induction es generalizing n with
  | nil => exact .done
  | cons x xs ih =>
    obtain ⟨⟨_,_,a,b,_,c,d,_,_⟩,rest⟩ := h
    rw [schedule,edits,stop]
    exact Flow.Series.cons.mpr ⟨_,Flow.VM.execution_iff.mp a.2.1,Flow.Series.cons.mpr
      ⟨_,Flow.VM.execution_iff.mp b.2.1,Flow.Series.cons.mpr
        ⟨_,Flow.VM.execution_iff.mp c.2.1,Flow.Series.cons.mpr
          ⟨_,Flow.VM.execution_iff.mp d.2.1,ih rest⟩⟩⟩⟩

def Serial (r : TypedChange.Row) (le : Bool) (n : Nat) (es : List Element) :=
  DataViewFlow.Trace (schedule n es) (shared n) () (shared (stop n es)) ∧ Rounds r le n es

theorem serial_iff : Serial r le n es ↔ Sequence r le n es := by
  have detail : Rounds r le n es ↔ Sequence r le n es := by
    induction es generalizing n with
    | nil => exact ⟨fun _ => .done,fun _ => trivial⟩
    | cons _ _ ih =>
      rw [Rounds,cycle_iff,ih]
      exact ⟨fun ⟨a,b⟩ => .next a b,fun ok => by cases ok; constructor <;> assumption⟩
  exact ⟨fun ok => detail.mp ok.2,fun ok => ⟨timeline (detail.mpr ok),detail.mpr ok⟩⟩

end JsProof.Test262.TypedChangeLengthComposition
