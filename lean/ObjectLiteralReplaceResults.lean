import ObjectLiteralReplaceArray

/-! Allocate each capture-free match array in search order.
The later rendering pass can recover the same entries. No target or
protected extra state from the initial heap is overwritten. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralReplace
open Values (Text Number)
open RegExpCore (Pattern Code Hit initial Scanned)
open Strings
open Strings.Occurrence (At)
open Strings.Replacement (First Matches next)

variable {S : Type}

inductive Stored (proto : ObjectId) (s : Text) :
    Heap S → List Hit → List ObjectId → Heap S → Prop where
  | nil : Stored proto s h [] [] h
  | next : RegExpCore.Materialized proto s 0 h (some a) (.normal (some i),u) →
      Stored proto s u more is t →
      Stored proto s h (a::more) (i::is) t

inductive Present (proto : ObjectId) (s : Text) (t : Heap S) :
    List Hit → List ObjectId → Prop where
  | nil : Present proto s t [] []
  | next : t.node i = some (RegExpCore.array proto s 0 a) → Present proto s t more is →
      Present proto s t (a::more) (i::is)

variable {h t : Heap S} {proto i : ObjectId} {s : Text}
  {ids : List ObjectId} {hits : List Hit} {o : Object}

theorem store (proto : ObjectId) (s : Text) (h : Heap S) (hits : List Hit) :
    ∃ ids t, Stored proto s h hits ids t := by
  induction hits generalizing h with
  | nil => exact ⟨[],h,.nil⟩
  | cons a more ih =>
    let u := h.allocate (RegExpCore.array proto s 0 a)
    obtain ⟨ids,t,run⟩ := ih u.2
    refine ⟨u.1::ids,t,.next ?_ run⟩
    exact .found rfl (Heap.allocate_fresh ..) (Heap.node_allocate ..)
      (RegExpCore.entries (by decide) ..)

theorem Stored.frame (made : Stored proto s h hits ids t) (start : h.node i = some o) :
    t.node i = some o := by
  induction made with
  | nil => exact start
  | @next h a i u more is t built _ ih =>
    cases built with
    | found allocated _ _ _ =>
      have old := Heap.allocate_preserves start (RegExpCore.array proto s 0 a)
      rw [allocated] at old
      exact ih old

theorem Stored.extra (made : Stored proto s h hits ids t) : t.extra = h.extra := by
  induction made with
  | nil => rfl
  | @next h a i u more is t built _ ih =>
    cases built with
    | found allocated _ _ _ =>
      rw [ih]
      exact (congrArg (fun p => p.2.extra) allocated).symm

theorem Stored.present (made : Stored proto s h hits ids t) :
    Present proto s t hits ids := by
  induction made with
  | nil => exact .nil
  | next built more ih =>
    cases built with
    | found _ _ node _ => exact .next (more.frame node) ih

end JsProof.Objects.LiteralReplace
