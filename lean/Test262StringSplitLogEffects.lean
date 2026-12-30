import Test262StringSplitLogCall

/-! Match the observed push order to the full conversion trace. The
second push is required even if ToUint32(limit) is zero. -/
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

def fields (p : Program) := Strings.Splitting.split p.subject (some p.delimiter)
  (uint (.ofNat p.limit))

def events (p : Program) (s : Sites) : List Strings.Event :=
  [.text (text p.subject) (.normal p.subject),
   .number (.object s.bound.owner) (.normal (.ofNat p.limit)),
   .text (.object s.delimiter.owner) (.normal p.delimiter)]

def trace (p : Program) (s : Sites) (w : World) : Strings.Trace State :=
  ⟨.normal (.text p.delimiter),w,events p s⟩

def Ran (p : Program) (s : Sites) (h w : World) :=
  Strings.SplitOrder.Executed uint (ops p s) h (text p.subject) (.object s.delimiter.owner)
    (.object s.bound.owner) (trace p s w) (.normal (fields p))

theorem ordered {p : Program} (ok : Strings.allowed p.subject = true)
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

def protocol (p : Program) (s : Sites) : Strings.Protocol.Ops State :=
  {StringSplit.dispatch with strings := ops p s}

def input (p : Program) (s : Sites) : Strings.Protocol.Input :=
  ⟨.split,text p.subject,.object s.delimiter.owner,.object s.bound.owner⟩

def split (p : Program) (s : Sites) (h : World) : Option World := do
  guard (Strings.allowed p.subject && Strings.allowed p.delimiter)
  let (.normal none,u) ← Strings.Protocol.run .es2025 (protocol p s) (input p s) h | none
  let t ← perform p s .number u
  let w ← perform p s .string t
  return (← allocate w (fields p)).2

def Split (p : Program) (s : Sites) (h out : World) :=
  ∃ u t w i, StringEdition.Listed .split ∧
    Strings.Protocol.Executed .es2025 (protocol p s) (input p s) h (.normal none,u) ∧
    Performed p s .number u t ∧ Performed p s .string t w ∧
    Ran p s u w ∧ Allocated w (fields p) i out

theorem executed {s : Sites} (ne : s.delimiter.fn ≠ s.bound.fn)
    (ok : split p s h = some out) : Split p s h out := by
  obtain ⟨_,sizes,a⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,gate,b⟩ := Assign.bind_some_iff.mp a
  split at b
  next u =>
    obtain ⟨t,f,c⟩ := Assign.bind_some_iff.mp b
    obtain ⟨w,g,d⟩ := Assign.bind_some_iff.mp c
    obtain ⟨⟨i,v⟩,made,done⟩ := Assign.bind_some_iff.mp d
    cases done
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp (GeneratorMeta.guarded sizes)
    have first := performed ne f
    have second := performed ne g
    exact ⟨u,t,w,i,StringEdition.listed _,Strings.Protocol.run_iff.mp gate,
      first,second,ordered left right first second,allocated made⟩
  next => cases b

end JsProof.Test262.StringSplitLog
