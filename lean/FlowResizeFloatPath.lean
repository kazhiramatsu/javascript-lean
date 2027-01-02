import FlowResizeFloatChoice
import FlowLinearPaired

/-! A single ordered write list determines the logical values even
when the caller may choose different valid NaN payloads at every
physical write. Preserve the actual byte store between writes. -/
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
open IteratorFloat (Effects)
open Flow.Linear (Paired.Program Paired.Path)
variable {ys : List Entry}

def save (n : Nat) (x : Entry) : Code Contents Unit :=
  .read fun a => .write (assign a n x) (.done ())

def program (n : Nat) (e : Element) (le : Bool) :
    Flow.Linear.Paired.Program Contents Bytes Entry where
  valid _ _ := True
  step a h x c k := c = assign a n x ∧ Updated n e le h x k
  code := save n
  projects := by
    rintro _ _ _ _ _ _ ⟨rfl,_⟩
    exact .read (.write .done)

def Written (n : Nat) (e : Element) (le : Bool) (data : Contents) (h : Bytes)
    (xs : List Entry) (t : Bytes) :=
  Flow.Linear.Paired.Path (program n e le) data h xs (fill n data xs) t

theorem written_iff : Written n e le data h xs t ↔ Effects n e le h xs t := by
  induction xs generalizing data h with
  | nil =>
    constructor
    · rintro ⟨_,_,rfl⟩; exact .done
    · intro ran;cases ran;exact ⟨True.intro,rfl,rfl⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨_,_,mid,⟨rfl,first⟩,rest⟩
      exact .write (updated_iff.mp first) ((ih (data:=assign data n x)).mp rest)
    · intro ran
      cases ran with
      | write one tail =>
        exact ⟨True.intro,assign data n x,_,⟨rfl,updated_iff.mpr one⟩,ih.mpr tail⟩

theorem trace (ok : Written n e le data h xs t) :
    Trace (Flow.Series.compile (save n) xs) data () (fill n data xs) :=
  Flow.Linear.Paired.trace ok

theorem append :
    Written n e le data h (xs ++ ys) t ↔
      ∃ k, Written n e le data h xs k ∧ Written n e le (fill n data xs) k ys t := by
  induction xs generalizing h data with
  | nil =>
    rw [List.nil_append]
    exact ⟨fun ran => ⟨h,⟨True.intro,rfl,rfl⟩,ran⟩,fun ⟨_,⟨_,_,rfl⟩,ran⟩ => ran⟩
  | cons x xs ih =>
    rw [List.cons_append]
    constructor
    · rintro ⟨_,_,mid,⟨rfl,first⟩,rest⟩
      obtain ⟨k,left,right⟩ := (ih (data:=assign data n x) (h:=mid)).mp rest
      exact ⟨k,⟨True.intro,_,mid,⟨rfl,first⟩,left⟩,right⟩
    · rintro ⟨k,⟨_,_,mid,⟨rfl,first⟩,left⟩,right⟩
      exact ⟨True.intro,_,mid,⟨rfl,first⟩,
        (ih (data:=assign data n x) (h:=mid)).mpr ⟨k,left,right⟩⟩

end JsProof.Test262.ResizeFloat
