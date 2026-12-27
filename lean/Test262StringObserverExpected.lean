import Test262StringObserverRealm
import ObjectArrayJoin

/-! The expected text is an independent computation. The array literal
is dense with only own data elements. We project away inherited methods
after selecting the pristine intrinsic Array.prototype.join. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringObserver
open Objects
open Values (Text)

structure Expected where
  start : Text
  items : List Text
  separator : Text
  deriving Repr, Lean.ToExpr

def Expected.slots (e : Expected) : Arrays.Slots :=
  e.items.map fun s => some (.primitive (.text s))

def joinOps : ArrayJoin.Ops State where
  base := ArraySearch.ordinary noGetter (fun _ _ => none)
    (fun h v => match v with
      | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
      | _ => none)
  text h v := (StringScripts.codec.asText v).map (fun c => (c,h))

def expected (h : World) (e : Expected) : Option Text := do
  let arr ← Arrays.literal (some 0) e.slots
  let (i,t) := h.allocate arr
  let out ← ArrayJoin.invoke joinOps t (.object i) (.primitive (.text e.separator)) e.items.length
  match out.1 with
  | .normal s =>
    let w := e.start ++ s
    if Strings.allowed w then return w else none
  | _ => none

def Expected.Computed (h : World) (e : Expected) (w : Text) : Prop :=
  ∃ arr i t s u cost, Arrays.literal (some 0) e.slots = some arr ∧
    h.allocate arr = (i,t) ∧
    ArrayJoin.Executes joinOps t (.object i) (.primitive (.text e.separator)) (.normal s,u) cost ∧
    cost ≤ e.items.length ∧ w = e.start ++ s ∧ Text.Representable w

theorem computed (ok : expected h e = some w) : e.Computed h w := by
  obtain ⟨arr,lit,rest⟩ := Assign.bind_some_iff.mp ok
  dsimp only at rest
  obtain ⟨⟨v,u⟩,joined,final⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨cost,ran,limit⟩ := ArrayJoin.invoke_iff.mp joined
  cases v with
  | normal s =>
    dsimp only at final
    split at final
    next allowed =>
      cases final
      exact ⟨arr,_,_,s,u,cost,lit,rfl,ran,limit,rfl,Strings.allowed_iff.mp allowed⟩
    next => cases final
  | _ => cases final

end JsProof.Test262.StringObserver
