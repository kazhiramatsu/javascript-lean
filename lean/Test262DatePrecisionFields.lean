import Test262DateRoundingClock

/-!
Put supplied fields through the shared conversion trace. The numeric
single-argument constructor instead applies TimeClip directly and
never uses the short-year adjustment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DatePrecision
open Objects.Dates
open Objects.Assign (bind_some_iff)
open DateFields (convert fill defaults separate Converted converted length_fill)
open DateRounding (clip clipped date Date date_order)

def adjust (p : Parts) := { p with year := fullYear p.year }

def compute (args : List DateFields.Term) : Option Epoch := do
  let ns ← convert (fill defaults args)
  let xs ← integers ns
  let p ← separate xs
  date (adjust p)

structure Computed (args : List DateFields.Term) (e : Epoch) : Prop where
  trace : ∃ ns xs p, Converted (fill defaults args) ns ∧ ns.length = 7 ∧
    integers ns = some xs ∧ separate xs = some p ∧ Date (adjust p) e
  valid : e.Valid

theorem computed {args e} (ok : compute args = some e) : Computed args e := by
  unfold compute at ok
  obtain ⟨ns,a,ok⟩ := bind_some_iff.mp ok
  obtain ⟨xs,b,ok⟩ := bind_some_iff.mp ok
  obtain ⟨p,c,ok⟩ := bind_some_iff.mp ok
  have cv := converted a
  have time := date_order ok
  exact ⟨⟨ns,xs,p,cv,cv.length.trans (length_fill defaults args),b,c,time⟩,time.valid⟩

def construct : List DateFields.Term → Option Epoch
  | [] => none
  | [x] => do
    let n ← DateFields.number x
    let v ← fromNumber n
    return clip v
  | x::y::tail => compute (x::y::tail)

inductive Constructed : List DateFields.Term → Epoch → Prop where
  | single : DateFields.Numbered x n → fromNumber n = some v → Constructed [x] (clip v)
  | fields : Computed (x::y::tail) e → Constructed (x::y::tail) e

theorem constructed {args e} (ok : construct args = some e) : Constructed args e ∧ e.Valid := by
  cases args with
  | nil => cases ok
  | cons x rest =>
    cases rest with
    | nil =>
      rw [construct] at ok
      obtain ⟨n,read,ok⟩ := bind_some_iff.mp ok
      obtain ⟨v,whole,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact ⟨.single (DateFields.numbered read) whole,clipped v⟩
    | cons y tail =>
      have run := computed (args := x::y::tail) ok
      exact ⟨.fields run,run.valid⟩

theorem zero_sign : Constructed [.integer true 0] (.finite 0) ∧
    (DateFields.result (.finite 0)).sameValue .posZero = true ∧
    (DateFields.result (.finite 0)).sameValue .negZero = false :=
  ⟨(constructed (args := [.integer true 0]) (e := .finite 0) rfl).1,rfl,rfl⟩

end JsProof.Test262.DatePrecision
