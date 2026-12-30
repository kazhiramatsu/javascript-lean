import Test262StringSplitLogInvoke

/-! The ordinary argument has no @@toPrimitive. Its first candidate
succeeds, using the original object as the method receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.StringSplitLog
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open StringSplitInputs (global Allocated allocate allocated)
open StringSplit (splitKey splitFn)
open StringSplitOrder (uint)
open Conversion (Hint)
open Conversion.Exotic (Converts)

def perform (p : Program) (s : Sites) (a : Hint) (h : World) : Option World := do
  let op := ops p s
  let i := (s.atHint a).owner
  let (.normal (.primitive .undef),u) ← op.conversion.get h i (.symbol op.toPrimitive) | none
  let (.normal (.object f),v) ← op.conversion.get u i a.first | none
  guard (decide (f = (s.atHint a).fn))
  push p.name s.log (p.note a) v

def Performed (p : Program) (s : Sites) (a : Hint) (h t : World) :=
  let op := ops p s
  let i := (s.atHint a).owner
  let f := Objects.Value.object (s.atHint a).fn
  ∃ u v, op.conversion.get h i (.symbol op.toPrimitive) = some (.normal .undef,u) ∧
    op.conversion.get u i a.first = some (.normal f,v) ∧
    op.conversion.call v f (.object i) [] = some (.normal (.primitive (p.answer a)),t) ∧
    Pushed p.name s.log (p.note a) v t ∧
    Converts op.conversion op.toPrimitive h (some a) (.object i)
      (.normal (.primitive (p.answer a)),t)

theorem performed {s : Sites} (ne : s.delimiter.fn ≠ s.bound.fn)
    (ok : perform p s a h = some t) : Performed p s a h t := by
  obtain ⟨_,symbol,b⟩ := Assign.bind_some_iff.mp ok
  split at b
  next u =>
    obtain ⟨_,method,c⟩ := Assign.bind_some_iff.mp b
    split at c
    next f v =>
      obtain ⟨_,same,done⟩ := Assign.bind_some_iff.mp c
      rw [of_decide_eq_true (GeneratorMeta.guarded same)] at method
      obtain ⟨valid,call⟩ := invoked ne a done
      refine ⟨u,v,symbol,method,call,pushed done,?_⟩
      exact Conversion.Exotic.FromObject.fallback symbol rfl
        (Conversion.ordinary_iff.mp (Conversion.first_primitive (hint := a) method valid call trivial))
    next => cases c
  next => cases b

theorem numeric (ok : Performed p s .number h t) :
    Strings.toNumber (ops p s) h (.object s.bound.owner) = some (.normal (.ofNat p.limit),t) := by
  obtain ⟨_,_,_,_,_,_,made⟩ := ok
  exact Strings.coerce_iff.mpr (.value made rfl)

theorem textual {p : Program} (admitText : Strings.allowed p.delimiter = true)
    (ok : Performed p s .string h t) :
    Strings.toText (ops p s) h (.object s.delimiter.owner) = some (.normal p.delimiter,t) := by
  obtain ⟨_,_,_,_,_,_,made⟩ := ok
  refine Strings.coerce_iff.mpr (.value made ?_)
  change (if Strings.allowed p.delimiter then some (Objects.Completion.normal p.delimiter) else none) = _
  rw [ite_eq_left admitText]

end JsProof.Test262.StringSplitLog
