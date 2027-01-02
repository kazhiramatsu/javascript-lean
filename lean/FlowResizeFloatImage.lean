import FlowResizeFloatPath

/-! Verify every live lane in ascending index order. Two independently
chosen encodings agreeing with the same logical contents give equal
decoded values, without requiring equal payload bytes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeFloat
open IteratorFloat (Entry Assertion Contents item state span room layout assign fill blank)
open IteratorResize (owner)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes zeros Encoding Update Admits Stores)
open Flow.Linear (Code machine effect require require_iff fetch isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {n i : Nat} {h t u : Bytes}
  {p : IteratorFloat.Program} {x : Entry} {xs : List Entry} {a : Assertion}
  {checks : List Assertion} {data : Contents}
open IteratorFloat (Effects Standard Image)

def check (e : Element) (le : Bool) (data : Contents) : Nat → Code Bytes Unit
  | 0 => .done ()
  | n+1 => (check e le data n).bind fun _ => .read fun mem =>
    require ((format e).decode ((span e le n).read mem) = item (data n)) (.done ())

theorem check_iff : Trace (check e le data n) h () t ↔ Image n e le data h ∧ h = t := by
  rw [Trace,Flow.VM.execution_iff]
  induction n generalizing t with
  | zero =>
    exact ⟨fun ran => by cases ran; exact ⟨fun _ bad => False.elim (Nat.not_lt_zero _ bad),rfl⟩,
      fun ⟨_,eq⟩ => by cases eq;exact .done⟩
  | succ n ih =>
    rw [check,Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,u,first,last⟩
      obtain ⟨earlier,rfl⟩ := ih.mp first
      obtain ⟨hit,done⟩ := require_iff.mp (Runs.read_iff.mp last)
      cases done
      refine ⟨?_,rfl⟩
      intro j small
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ small) with rfl|lt
      · exact hit
      · exact earlier _ lt
    · rintro ⟨all,rfl⟩
      exact ⟨(),h,ih.mpr ⟨fun j lt => all j (Nat.lt_succ_of_lt lt),rfl⟩,
        .read (require_iff.mpr ⟨all n (Nat.lt_succ_self _),.done⟩)⟩

theorem independent (left : Trace (check e le data n) h () h)
    (right : Trace (check e le data n) t () t) (inside : i < n) :
    (state n e le h).value i = (state n e le t).value i :=
  (IteratorFloat.concrete (check_iff.mp left).1 inside).trans
    (IteratorFloat.concrete (check_iff.mp right).1 inside).symm

def Initialized (p : IteratorFloat.Program) (le : Bool) (e : Element) :=
  ∃ h, Written p.size e le blank zeros p.writes h ∧
    Trace (Flow.Series.compile (write e le) p.writes) (room p.size e zeros) () (room p.size e h)

theorem initialized_iff : Initialized p le e ↔
    ∃ h, Effects p.size e le zeros p.writes h ∧ Standard p.size e le zeros p.writes h :=
  ⟨fun ⟨h,history,usual⟩ => ⟨h,written_iff.mp history,standard_iff.mp usual⟩,
    fun ⟨h,history,usual⟩ => ⟨h,written_iff.mpr history,standard_iff.mpr usual⟩⟩

def Every (p : IteratorFloat.Program) (e : Element) (le : Bool) (prop : Bytes → Prop) :=
  ∀ h, Written p.size e le blank zeros p.writes h →
    Trace (check e le p.contents p.size) h () h ∧ prop h

theorem every_iff {left right : Bytes → Prop} (law : ∀ h, left h ↔ right h) :
    Every p e le left ↔
      ∀ h, Effects p.size e le zeros p.writes h → Image p.size e le p.contents h ∧ right h := by
  constructor
  · intro ok h ran
    obtain ⟨seen,all⟩ := ok h (written_iff.mpr ran)
    exact ⟨(check_iff.mp seen).1,(law h).mp all⟩
  · intro ok h ran
    obtain ⟨seen,all⟩ := ok h (written_iff.mp ran)
    exact ⟨check_iff.mpr ⟨seen,rfl⟩,(law h).mpr all⟩

end JsProof.Test262.ResizeFloat
