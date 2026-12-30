import Test262StringSplitSequenceInputs

/-! Select the first conversion method by identity. Here += performs an actual read, string concatenation,
size check and global write in each executed callback. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

namespace JsProof.Test262.StringSplitSequence
open Objects
open Values (Text Datum Number)
open TypedArrayBrands (Reader Tokens)
open PrimitiveHome (key)
open StringScripts (World State getter proto)
open RegExpMatch (Lookup Resolved resolve resolved)
open Strings.Composition (text)
open RegExpIterator (globalId functionPrototype)
open RegExpTextSeparator (initial Source methodId)
open Conversion (Hint)
open Conversion.Exotic (Converts)
def select (s : Sites) (v : Objects.Value) : Option Hint :=
  if v = .object s.delimiter.fn then some .string
  else if v = .object s.bound.fn then some .number else none

theorem selected {s : Sites} (ne : s.delimiter.fn ≠ s.bound.fn) (a : Hint) :
    select s (.object (s.atHint a).fn) = some a := by
  cases a with
  | string => rw [select,Sites.atHint,ite_eq_left rfl]
  | number =>
    have diff : Objects.Value.object (s.atHint .number).fn ≠ .object s.delimiter.fn :=
      fun eq => ne (Objects.Value.object.inj eq).symm
    rw [select,ite_eq_right diff,Sites.atHint,ite_eq_left rfl]

def invoke (p : Head) (s : Sites) (h : World) (f recv : Objects.Value) (args : List Objects.Value) :
    Option (Outcome State Objects.Value) := do
  let a ← select s f
  guard (recv = .object (s.atHint a).owner ∧ args = [])
  let t ← append p.log (p.entry a) h
  return (.normal (.primitive (p.answer a)),t)

def ops (p : Head) (s : Sites) : Strings.Ops State :=
  {StringCalls.ops with
    conversion.callable := fun h v => (select s v).isSome || StringCalls.ops.conversion.callable h v
    conversion.call := invoke p s}

theorem invoked {s : Sites} {p : Head} (ne : s.delimiter.fn ≠ s.bound.fn) (a : Hint)
    (done : append p.log (p.entry a) h = some t) :
    (ops p s).conversion.callable h (.object (s.atHint a).fn) = true ∧
    (ops p s).conversion.call h (.object (s.atHint a).fn) (.object (s.atHint a).owner) [] =
      some (.normal (.primitive (p.answer a)),t) := by
  unfold ops
  dsimp only
  rw [invoke,selected ne a]
  refine ⟨rfl,Assign.bind_some_iff.mpr ⟨a,rfl,?_⟩⟩
  refine Assign.bind_some_iff.mpr ⟨(),?_,Assign.bind_some_iff.mpr ⟨t,done,rfl⟩⟩
  unfold guard
  rw [ite_eq_left (And.intro rfl rfl)]
  rfl

def perform (p : Head) (s : Sites) (a : Hint) (h : World) : Option World := do
  let op := ops p s
  let i := (s.atHint a).owner
  let (.normal (.primitive .undef),u) ← op.conversion.get h i (.symbol op.toPrimitive) | none
  let (.normal (.object f),v) ← op.conversion.get u i a.first | none
  guard (decide (f = (s.atHint a).fn))
  append p.log (p.entry a) v

def Performed (p : Head) (s : Sites) (a : Hint) (h t : World) :=
  let op := ops p s
  let i := (s.atHint a).owner
  let f := Objects.Value.object (s.atHint a).fn
  ∃ u v, op.conversion.get h i (.symbol op.toPrimitive) = some (.normal .undef,u) ∧
    op.conversion.get u i a.first = some (.normal f,v) ∧
    op.conversion.call v f (.object i) [] = some (.normal (.primitive (p.answer a)),t) ∧
    Appended p.log (p.entry a) v t ∧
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
      refine ⟨u,v,symbol,method,call,appended done,?_⟩
      exact Conversion.Exotic.FromObject.fallback symbol rfl
        (Conversion.ordinary_iff.mp (Conversion.first_primitive (hint := a) method valid call trivial))
    next => cases c
  next => cases b

theorem numeric (ok : Performed p s .number h t) :
    Strings.toNumber (ops p s) h (.object s.bound.owner) = some (.normal (.ofNat p.limit),t) := by
  obtain ⟨_,_,_,_,_,_,made⟩ := ok
  exact Strings.coerce_iff.mpr (.value made rfl)

theorem textual {p : Head} (admitText : Strings.allowed p.delimiter = true)
    (ok : Performed p s .string h t) :
    Strings.toText (ops p s) h (.object s.delimiter.owner) = some (.normal p.delimiter,t) := by
  obtain ⟨_,_,_,_,_,_,made⟩ := ok
  refine Strings.coerce_iff.mpr (.value made ?_)
  change (if Strings.allowed p.delimiter then some (Objects.Completion.normal p.delimiter) else none) = _
  rw [ite_eq_left admitText]

end JsProof.Test262.StringSplitSequence
