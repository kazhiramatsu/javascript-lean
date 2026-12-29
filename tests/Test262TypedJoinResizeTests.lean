import Test262TypedJoinResize
import Test262TypedJoinResizeDigits

/-!
A single tracking Uint8Array, first grown and then shrunk inside
separator conversion. The second invocation sees the first invocation's
writes. Check both correct strings and exclude both stale alternatives.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace JsProof.Test262.TypedJoinResize.Control
open Objects Values
open Assignments (ascii)
open DataViews (Span Bytes)
open Resizable (Block resized Resize)
open TypedJoinDetach (Executed)

open TypedJoin (digits front fold)
open ByteConversions (Column)

theorem printedDigit {n : Number} {text : Text}
    (repr : NumberText.render n = some text) (valid : Strings.allowed text = true) :
    digits (.number n) = some text := by
  simp only [digits,TypedJoin.codec,Strings.Codec.asText,Strings.Codec.render,repr]
  change (do
    let .normal units ← (if Strings.allowed text then some (Completion.normal text) else none) | none
    return units) = some text
  rw [valid]
  rfl

theorem prepend {sep acc units next out : Text} {k : Nat} {x : Datum} {xs : Column}
    (repr : digits x = some units)
    (append : (do ArrayJoin.append (← front sep k acc) units) = some next)
    (rest : fold sep (k+1) next xs = some out) :
    fold sep k acc (x::xs) = some out := by
  rw [fold,repr]
  cases h : front sep k acc with
  | none => rw [h] at append; cases append
  | some h' =>
    rw [h] at append
    change ArrayJoin.append h' units = some next at append
    change (ArrayJoin.append h' units).bind (fun s => fold sep (k+1) s xs) = some out
    rw [append]
    exact rest

def store (i value : Nat) : Bytes → Bytes := (Span.mk 0 i 1 true).write value

def first : Block :=
  ⟨3,7,store 2 9 (store 1 8 (store 0 7 (fun _ _ => 0)))⟩

def grown := resized 0 first 5
def filled : Block := {grown with data := store 4 2 (store 3 1 grown.data)}
def smaller := resized 0 filled 1

def prefixValues : ByteConversions.Column := [.number (.ofNat 7),.number (.ofNat 8),.number (.ofNat 9)]
def currentValues : ByteConversions.Column := prefixValues ++ [.number (.ofNat 1),.number (.ofNat 2)]
def shorterValues : ByteConversions.Column := [.number (.ofNat 7),.undef,.undef,.undef,.undef]

theorem growth : Resize 0 first 5 true (true,grown) := .transferred (by decide)
theorem shrink : Resize 0 filled 1 true (true,smaller) := .transferred (by decide)

theorem writes :
    (record grown.size).length = some 5 ∧ grown.data 0 3 = 0 ∧ grown.data 0 4 = 0 ∧
    TypedRange.Indexed (record filled.size) true filled.data currentValues :=
  ⟨rfl,rfl,rfl,indexed (a:=snapshot filled) (by decide) (by kernel_rfl)⟩

theorem assembled {before after : Block} {xs : ByteConversions.Column} {sep out : Text}
    (old : (record before.size).length = some xs.length)
    (small : xs.length ≤ 10)
    (valid : Strings.allowed sep = true)
    (read : matchesAt (snapshot after) 0 xs = true)
    (printed : TypedJoin.fold sep 0 [] xs = some out) :
    Executed (record before.size) (snapshot after) sep out :=
  TypedJoinDetach.executed rfl rfl old valid (indexed small read) printed

theorem growing :
    Executed (record first.size) (snapshot filled) (ascii "/") (ascii "7/8/9") :=
  assembled (before:=first) (after:=filled) (xs:=prefixValues) rfl (by decide) rfl (by kernel_rfl)
    (prepend (next:=[55]) (printedDigit seven rfl) rfl
      (prepend (next:=[55,47,56]) (printedDigit eight rfl) rfl
        (prepend (next:=[55,47,56,47,57]) (printedDigit nine rfl) rfl rfl)))

theorem shrinking :
    Executed (record filled.size) (snapshot smaller) (ascii ":") (ascii "7::::") :=
  assembled (before:=filled) (after:=smaller) (xs:=shorterValues) rfl (by decide) rfl (by kernel_rfl)
    (prepend (next:=[55]) (printedDigit seven rfl) rfl (by kernel_rfl))

theorem no_extensions :
    ¬ Executed (record first.size) (snapshot filled) (ascii "/") (ascii "7/8/9/1/2") :=
  excludes growing _ (by decide)

theorem separators_remain :
    ¬ Executed (record filled.size) (snapshot smaller) (ascii ":") (ascii "7") :=
  excludes shrinking _ (by decide)

theorem repeated :
    Executed (record smaller.size) (snapshot smaller) (ascii ":") (ascii "7") :=
  assembled (before:=smaller) (after:=smaller) (xs:=[.number (.ofNat 7)]) rfl (by decide) rfl
    (by kernel_rfl) (prepend (next:=[55]) (printedDigit seven rfl) rfl rfl)

def fill (b : Block) : Block := { b with data := store 4 2 (store 3 1 b.data) }

theorem sequence {u v : Block}
    (up : Resize 0 first 5 true (true,u))
    (down : Resize 0 (fill u) 1 true (true,v)) :
    Executed (record first.size) (snapshot (fill u)) (ascii "/") (ascii "7/8/9") ∧
    Executed (record u.size) (snapshot v) (ascii ":") (ascii "7::::") ∧
    Executed (record v.size) (snapshot v) (ascii ":") (ascii "7") := by
  have eq := (Prod.mk.inj (up.unique growth)).2
  subst u
  have eq := (Prod.mk.inj (down.unique shrink)).2
  subst v
  exact ⟨growing,shrinking,repeated⟩

end JsProof.Test262.TypedJoinResize.Control

#print axioms JsProof.Test262.TypedJoinResize.fetch_cell
#print axioms JsProof.Test262.TypedJoinResize.matches_cell
#print axioms JsProof.Test262.TypedJoinResize.indexed
#print axioms JsProof.Test262.TypedJoinResize.observed
#print axioms JsProof.Test262.TypedJoinResize.only_output
#print axioms JsProof.Test262.TypedJoinResize.excludes
#print axioms JsProof.Test262.TypedJoinResize.Control.seven
#print axioms JsProof.Test262.TypedJoinResize.Control.eight
#print axioms JsProof.Test262.TypedJoinResize.Control.nine
#print axioms JsProof.Test262.TypedJoinResize.Control.printedDigit
#print axioms JsProof.Test262.TypedJoinResize.Control.prepend
#print axioms JsProof.Test262.TypedJoinResize.Control.assembled
#print axioms JsProof.Test262.TypedJoinResize.Control.growth
#print axioms JsProof.Test262.TypedJoinResize.Control.shrink
#print axioms JsProof.Test262.TypedJoinResize.Control.writes
#print axioms JsProof.Test262.TypedJoinResize.Control.growing
#print axioms JsProof.Test262.TypedJoinResize.Control.shrinking
#print axioms JsProof.Test262.TypedJoinResize.Control.no_extensions
#print axioms JsProof.Test262.TypedJoinResize.Control.separators_remain
#print axioms JsProof.Test262.TypedJoinResize.Control.repeated
#print axioms JsProof.Test262.TypedJoinResize.Control.sequence
