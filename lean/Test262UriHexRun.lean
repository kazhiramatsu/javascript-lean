import Test262UriHexEscape

/-!
Each iteration constructs the string from its actual UTF-16 input, allocates a same-realm URIError and enters the successful catch. No false assignment executes on this path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriHex
open JsProof.Values
open UriCodec (Mode escape Malformed)
open UriReject (Ready Reject Caught Repeated pad)

open ErrorFamily (World)

structure Program where
  mode : Mode
  hole : Hole
  deriving Repr,DecidableEq,Lean.ToExpr

def approved (p : Program) := p.hole.approved

def Visit (p : Program) (u : Nat) (h t : World) :=
  Generated p.hole u ∧ Caught p.mode (p.hole.argument u) h t

inductive Traversed (p : Program) : List (Nat × Nat) → World → World → Prop where
  | finish : Traversed p [] h h
  | row : Repeated (Visit p) r.1 (width r) h t → Traversed p rest t w →
      Traversed p (r::rest) h w

theorem execute (ok : approved p = true) (rs : List (Nat × Nat))
    (subset : ∀ r ∈ rs, r ∈ intervals) (ready : Ready h) :
    ∃ t, Ready t ∧ Traversed p rs h t := by
  induction rs generalizing h with
  | nil => exact ⟨h,ready,.finish⟩
  | cons r rs ih =>
    obtain ⟨le,_,inside⟩ := members r (subset r (.head _))
    have run : ∃ t, Ready t ∧ Repeated (Visit p) r.1 (width r) h t := by
      apply UriReject.repeat_all _ _ _ ready
      intro u lo hi current stable
      rw [width,← Nat.add_assoc,Nat.add_sub_of_le le] at hi
      have selected := inside _ lo (Nat.le_of_lt_succ hi)
      have good := reject p.mode (x:=p.hole) ok selected
      obtain ⟨next,hit⟩ := UriReject.catchable good stable .absent
      exact ⟨_,next,generated _ (selected_iff.mp selected).1,hit⟩
    obtain ⟨t,st,row⟩ := run
    obtain ⟨w,last,rest⟩ := ih (fun r mem => subset r (.tail _ mem)) st
    exact ⟨w,last,.row row rest⟩

theorem Traversed.allocations (run : Traversed p rs h t) :
    t.heap.nodes.length = h.heap.nodes.length + total rs := by
  induction run with
  | finish => rfl
  | row first _ ih =>
    have eq := first.growth (k:=1) (fun _ _ _ ok => Caught.growth ok.2)
    rw [Nat.mul_one] at eq
    rw [ih,eq,total,Nat.add_assoc]

structure Exit where
  i : Nat
  j : Nat
  value : Datum
  result : Bool
  deriving Repr,DecidableEq,Lean.ToExpr

inductive Finished : List (Nat × Nat) → Nat → Nat → Exit → Prop where
  | done : Finished [] i j ⟨i,j,.undef,true⟩
  | next : Finished rs (i+1) (r.2+1) out → Finished (r::rs) i j out

theorem exit_actual : Finished intervals 0 0 ⟨4,65536,.undef,true⟩ :=
  .next (.next (.next (.next .done)))

theorem Finished.unique (a : Finished rs i j out) (b : Finished rs i j other) : out = other := by
  induction a with
  | done => cases b; rfl
  | next _ ih => cases b with | next step => exact ih step

def Executes (p : Program) (h t : World) (out : Exit) :=
  Ready h ∧ Traversed p intervals h t ∧ Finished intervals 0 0 out

theorem all (ok : approved p = true) (ready : Ready h) :
    ∃ t, Ready t ∧ Executes p h t ⟨4,65536,.undef,true⟩ ∧
      t.heap.nodes.length = h.heap.nodes.length + 65514 := by
  obtain ⟨t,st,run⟩ := execute ok intervals (fun _ mem => mem) ready
  exact ⟨t,st,⟨ready,run,exit_actual⟩,run.allocations⟩

end JsProof.Test262.UriHex
