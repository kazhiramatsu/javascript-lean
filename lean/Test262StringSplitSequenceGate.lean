import Test262StringSplitSequenceCalls

/-! The protocol gate runs before primitive coercions. Only an absent
@@split reaches the Number conversion, then the separator conversion,
then ordinary splitting at the computed unsigned limit. -/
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
open StringSplitOrder (uint)
open StringSplit (Dense dense)

def allocate (h : World) (xs : List Text) : Option (ObjectId × World) := do
  let o ← Arrays.literal (some 1) (StringSplit.slots xs)
  return h.allocate o

def Allocated (h : World) (xs : List Text) (i : ObjectId) (t : World) :=
  ∃ o, Arrays.literal (some 1) (StringSplit.slots xs) = some o ∧ h.allocate o = (i,t) ∧
    h.node i = none ∧ t.node i = some o ∧ Dense o xs

theorem allocated (ok : allocate h xs = some (i,t)) : Allocated h xs i t := by
  obtain ⟨o,built,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  exact ⟨o,built,rfl,h.allocate_fresh o,h.node_allocate _,dense built⟩

def fields (p : Head) := Strings.Splitting.split p.subject (some p.delimiter)
  (uint (.ofNat p.limit))

def events (p : Head) (s : Sites) : List Strings.Event :=
  [.text (text p.subject) (.normal p.subject),
   .number (.object s.bound.owner) (.normal (.ofNat p.limit)),
   .text (.object s.delimiter.owner) (.normal p.delimiter)]

def trace (p : Head) (s : Sites) (w : World) : Strings.Trace State :=
  ⟨.normal (.text p.delimiter),w,events p s⟩

def Ran (p : Head) (s : Sites) (h w : World) :=
  Strings.SplitOrder.Executed uint (ops p s) h (text p.subject) (.object s.delimiter.owner)
    (.object s.bound.owner) (trace p s w) (.normal (fields p))

theorem ordered {p : Head} (ok : Strings.allowed p.subject = true)
    (valid : Strings.allowed p.delimiter = true)
    (first : Performed p s .number h u) (second : Performed p s .string u w) :
    Ran p s h w := by
  have subject : Strings.toText (ops p s) h (text p.subject) = some (.normal p.subject,h) := by
    refine Strings.coerce_iff.mpr (.value (x := text p.subject) rfl ?_)
    change (if Strings.allowed p.subject then some (Objects.Completion.normal p.subject) else none) = _
    rw [ite_eq_left ok]
  apply Strings.SplitOrder.execute_iff.mp
  unfold Strings.SplitOrder.run
  refine Assign.bind_some_iff.mpr ⟨trace p s w,?_,rfl⟩
  exact Strings.SplitOrder.normal_iff.mpr
    ⟨_,_,_,_,_,subject,.given (fun bad => by cases bad) (numeric first),textual valid second,rfl,rfl⟩

def protocol (p : Head) (s : Sites) : Strings.Protocol.Ops State :=
  {StringSplit.dispatch with strings := ops p s}

def input (p : Head) (s : Sites) : Strings.Protocol.Input :=
  ⟨.split,text p.subject,.object s.delimiter.owner,.object s.bound.owner⟩

def split (p : Head) (s : Sites) (h : World) : Option (ObjectId × World) := do
  guard (Strings.allowed p.subject && Strings.allowed p.delimiter)
  let (.normal none,u) ← Strings.Protocol.run .es2025 (protocol p s) (input p s) h | none
  let t ← perform p s .number u
  let w ← perform p s .string t
  allocate w (fields p)

def Split (p : Head) (s : Sites) (h : World) (i : ObjectId) (out : World) :=
  ∃ u t w, StringEdition.Listed .split ∧
    Strings.Protocol.Executed .es2025 (protocol p s) (input p s) h (.normal none,u) ∧
    Performed p s .number u t ∧ Performed p s .string t w ∧
    Ran p s u w ∧ Allocated w (fields p) i out

theorem executed {s : Sites} (ne : s.delimiter.fn ≠ s.bound.fn)
    (ok : split p s h = some (i,out)) : Split p s h i out := by
  obtain ⟨_,sizes,a⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,gate,b⟩ := Assign.bind_some_iff.mp a
  split at b
  next u =>
    obtain ⟨t,f,c⟩ := Assign.bind_some_iff.mp b
    obtain ⟨w,g,d⟩ := Assign.bind_some_iff.mp c
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded sizes)
    have first := performed ne f
    have second := performed ne g
    exact ⟨u,t,w,StringEdition.listed _,Strings.Protocol.run_iff.mp gate,
      first,second,ordered left right first second,allocated d⟩
  next => cases b

end JsProof.Test262.StringSplitSequence
