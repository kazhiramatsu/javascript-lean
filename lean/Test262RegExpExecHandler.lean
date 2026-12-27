import Test262RegExpExecApply

/-! Callback fragments for observing abrupt paths of RegExpExec. A
user method installs its own result, including an accessor on "0" or
an element whose ToPrimitive throws. An assignment to the matcher
updates lastIndex before returning the separate one-element array. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpExecError
open Objects
open Values (Text Datum)
open StringScripts (State World proto getter)
open RegExpExec (zeroKey lastKey)

inductive Body where
  | raise
  | entry
  | conversion
  | last (text : Text)
  | primitive (d : Datum)
  deriving Lean.ToExpr

def poison (k : Key) : StringScripts.Argument :=
  .object [(k,.method ⟨none,.raise⟩)]

def result (h : World) (v : Objects.Value) : Option (Outcome State Objects.Value) := do
  let (i,t) := h.allocate (← Arrays.literal (some 1) [some v])
  return (.normal (.object i),t)

def evaluate : RegExpActions.Callback Body := fun b h i _ =>
  match b with
  | .raise => some (StringScripts.raiseError h)
  | .primitive d => some (.normal (.primitive d),h)
  | .entry =>
    let (fn,t) := h.allocate (proto RegExpIterator.functionPrototype)
    let (obj,u) := t.allocate (proto 0 [(zeroKey,.accessor (some fn) none true true)])
    some (.normal (.object obj),u)
  | .conversion => do
    let (v,t) ← StringScripts.evaluate (poison Conversion.toStringKey) h
    result t v
  | .last text => do
    let (v,t) ← StringScripts.evaluate (poison Conversion.valueOfKey) h
    let (.normal true,w) ← Objects.set getter t i lastKey v (.object i) 3 | none
    result w (.primitive (.text text))

theorem assigned (done : evaluate (.last text) h i s = some out) :
    ∃ v t w, StringScripts.evaluate (poison Conversion.valueOfKey) h = some (v,t) ∧
      Objects.Set getter t i lastKey v (.object i) 3 (.normal true,w) ∧
      result w (.primitive (.text text)) = some out := by
  unfold evaluate at done
  generalize eval : StringScripts.evaluate (poison Conversion.valueOfKey) h = r at done
  obtain ⟨⟨v,t⟩,expr,rest⟩ := Assign.bind_some_iff.mp done
  obtain ⟨⟨c,w⟩,write,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next _ eq => cases eq; exact ⟨v,t,w,expr,set_iff.mpr write,rest⟩
  next => cases rest

theorem fresh (done : result h v = some out) :
    ∃ i t, h.node i = none ∧ h.allocate (Arrays.build (some 1) 1 [some v]) = (i,t) ∧
      out = (.normal (.object i),t) := by
  change some (_,_) = some out at done
  cases done
  exact ⟨_,_,h.allocate_fresh (Arrays.build (some 1) 1 [some v]),rfl,rfl⟩

end JsProof.Test262.RegExpExecError
