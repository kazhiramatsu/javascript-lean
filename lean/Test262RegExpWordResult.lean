import Test262RegExpWordFrame

/-! RegExpBuiltinExec for a one-unit match with no captures. Materialize
the one-element match array and its metadata, then allocate a different
ordinary iterator result. Every ordinary read has the original receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpWord
open Objects
open Strings.WordPattern (Cursor Reply Step single)
open Strings.RegExpIteration (Item)
open Values (Text Number)
open PrimitiveHome (key)
open StringScripts (World getter)
open Strings.Composition (text)

def array (s : Text) (i u : Nat) : Object :=
  let a := Arrays.build (some 1) 1 []
  let b := a.put (key "index") (.fresh (.primitive (.number (.ofNat i))))
  let c := b.put (key "input") (.fresh (text s))
  let d := c.put (key "0") (.fresh (text [u]))
  d.put (key "groups") (.fresh .undef)

def Reads (h : World) (j : ObjectId) (k : Key) (v : Objects.Value) :=
  Get getter h j k (.object j) 1 (.normal v,h)

structure MatchReads (s : Text) (i u j : Nat) (t : World) : Prop where
  length : Reads t j Assign.lengthKey (.primitive (.number (.ofNat 1)))
  element : Reads t j (key "0") (text [u])
  index : Reads t j (key "index") (.primitive (.number (.ofNat i)))
  input : Reads t j (key "input") (text s)
  groups : Reads t j (key "groups") .undef

theorem read_match {t : World} (node : t.node j = some (array s i u)) : MatchReads s i u j t := by
  exact ⟨⟨_,.own node (d := Arrays.lengthDesc 1 true) rfl,.data⟩,
    ⟨_,.own node (d := .fresh (text [u])) rfl,.data⟩,
    ⟨_,.own node (d := .fresh (.primitive (.number (.ofNat i)))) rfl,.data⟩,
    ⟨_,.own node (d := .fresh (text s)) rfl,.data⟩,
    ⟨_,.own node (d := .fresh .undef) rfl,.data⟩⟩

def ObjectReply (h t : World) (value : Objects.Value) (done : Bool) :=
  ∃ i, IteratorResult.Created h 0 value done i t ∧
    Reads t i IteratorResult.doneKey (.primitive (.flag done)) ∧
    Reads t i IteratorResult.valueKey value

theorem reply (live : Live v c h) (value : Objects.Value) (flag : Bool) :
    ∃ t, ObjectReply h t value flag ∧ Live v c t := by
  have created := IteratorResult.created h 0 value flag
  obtain ⟨first,lastRead⟩ := created.reads getter
  exact ⟨_,⟨_,created,lastRead,first⟩,live.allocated (IteratorResult.object 0 value flag)⟩

inductive Delivered (g : Bool) (h : World) : Item → World → Prop where
  | endOfInput : ObjectReply h t .undef true → Delivered g h .undefined t
  | matched : h.allocate (array s i u) = (j,t) → h.node j = none →
      t.node j = some (array s i u) →
      (g = true → Reads t j (key "0") (text [u]) ∧
        Strings.Coerced StringCalls.ops t (text [u]) .string StringScripts.codec.asText
          (.normal [u],t) ∧ [u] ≠ []) →
      ObjectReply t w (.object j) false → MatchReads s i u j w →
      Delivered g h (.result (single s i u)) w

theorem yielded (live : Live v c h) (valid : Text.Representable [u]) (s : Text)
    (g : Bool) (i : Nat) :
    ∃ w, Delivered g h (.result (single s i u)) w ∧ Live v c w := by
  have node := h.node_allocate (array s i u)
  obtain ⟨w,done,kept⟩ := reply (live.allocated (array s i u)) (.object (h.allocate (array s i u)).1) false
  obtain ⟨k,made,fields⟩ := done
  have present := made.2.2.1 _ _ node
  refine ⟨w,.matched rfl (h.allocate_fresh (array s i u)) node (fun _ => ?_) ⟨k,made,fields⟩ (read_match present),
    kept⟩
  · exact ⟨(read_match node).element,
      Strings.coerce_iff.mp (Strings.Composition.as_text valid StringCalls.ops _),by intro no;cases no⟩


end JsProof.Test262.RegExpWord
