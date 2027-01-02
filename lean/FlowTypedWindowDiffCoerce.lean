import FlowTypedWindowDiffDispatch
import FlowTypedWindowSizesFile
import Test262TypedWindowDiff

/-! Default-hint conversion checks the exotic hook, then the two
ordinary methods. The joined text must fit between the surrounding
test messages for every allowed prefix and suffix. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowDiffComposition
open TypedWindowDiff
open TypedWindow (Row output post rebase Event Memory)
open TypedSpecies (Input original resultId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open Values (Text)
open GeneratorMeta (V)
open Flow.Linear (Code machine effect)
open DataViewFlow (Trace)
variable {a : Snapshot} {r : Row} {h t : Memory} {e : Element} {f : Factory}
  {s : Text} {out : Objects.Completion V} {le : Bool} {mem : Bytes}
open Flow.Effect (Implements)
open TypedWindowSizes (layout)
open TypedArrayStates (Layout)
open TypedRangeComposition (Linked linked_iff)
open TypedJoinComposition (execute execute_iff)

def call (a : Snapshot) (v self : V) (args : List V) : Code Memory (Objects.Completion V) :=
  if self = receiver ∧ args = [] then
    if v = .object 1 then .done (.normal self)
    else if v = .object method.id then stringify a self
    else .blocked "unknown conversion method"
  else .blocked "unexpected conversion call"

theorem call_iff (a : Snapshot) (v self args) :
    Implements machine (call a v self args) (fun h => (coercion a).call h v self args) := by
  intro h out t
  dsimp only [coercion]
  unfold call
  by_cases right : self = receiver ∧ args = []
  · rw [ite_eq_left right,ite_eq_left right]
    by_cases first : v = .object 1
    · rw [ite_eq_left first,ite_eq_left first]
      exact Implements.done _
    · rw [ite_eq_right first,ite_eq_right first]
      by_cases second : v = .object method.id
      · rw [ite_eq_left second,ite_eq_left second]
        exact Flow.JoinDispatch.stringify_iff (linked a) self
      · rw [ite_eq_right second,ite_eq_right second]; exact Implements.blocked _
  · rw [ite_eq_right right,ite_eq_right right]; exact Implements.blocked _

def methods (a : Snapshot) : Flow.Coercion.Methods (List Event) Empty Empty :=
  ⟨lookupKey,(coercion a).callable,call a⟩

theorem modeled (a : Snapshot) : Flow.Coercion.Models machine (methods a) (coercion a) :=
  ⟨lookup_iff,fun _ _ => rfl,call_iff a⟩

def convert (a : Snapshot) :=
  Flow.Coercion.run (methods a) Symbols.Constant.toPrimitive.id none receiver

theorem convert_iff :
    Trace (convert a) h out t ↔ Objects.Conversion.Exotic.Converts (coercion a)
      Symbols.Constant.toPrimitive.id h none receiver (out,t) :=
  Flow.VM.execution_iff.trans (Flow.Coercion.converts (modeled a))

def Found (l : Layout) :=
  let h := TypedArrayFamily.projection l.kind .prototype (.named method.key)
  ∀ fn, Trace (TypedRangeComposition.read l.kind method.key fn) h (.normal (.object method.id)) h

theorem found_iff {l : Layout} : Found l ↔ StringLookup l := by
  unfold Found StringLookup
  dsimp only
  apply forall_congr'
  intro fn
  rw [TypedRangeComposition.read,Trace,Flow.VM.execution_iff,
    Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches fn),Objects.get_iff]
  exact Iff.rfl

def Adds (x y z : Text) := Trace (Flow.JoinSchedule.add x y) h0 (.normal z) h0

theorem adds_iff {x y z : Text} : Adds x y z ↔ Objects.ArrayJoin.append x y = some z := by
  rw [Adds,Trace,Flow.VM.execution_iff,Flow.JoinSchedule.add_iff (sys:=machine) x y]
  dsimp only
  cases Objects.ArrayJoin.append x y with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => (nomatch bad)⟩
  | some t =>
    change some (Objects.Completion.normal t,h0) = some (.normal z,h0) ↔ _
    exact ⟨fun hit => by cases hit; rfl, fun hit => by cases hit; rfl⟩

def Printable (s : Text) :=
  ∀ x y z : Text, x.length ≤ 4096 → y.length ≤ 4096 → z.length ≤ 4096 →
    ∃ a b c, Adds x y a ∧ Adds a s b ∧ Adds b z c

theorem printable_iff : Printable s ↔ Fits s := by
  constructor
  · intro ok x y z hx hy hz
    obtain ⟨a,b,c,i,j,k⟩ := ok x y z hx hy hz
    exact ⟨a,b,c,adds_iff.mp i,adds_iff.mp j,adds_iff.mp k⟩
  · intro ok x y z hx hy hz
    obtain ⟨a,b,c,i,j,k⟩ := ok x y z hx hy hz
    exact ⟨a,b,c,adds_iff.mpr i,adds_iff.mpr j,adds_iff.mpr k⟩

def Convey (a : Snapshot) :=
  a.record.id = resultId ∧ Found (layout a.record) ∧
    Linked "join" TypedJoin.method (layout a.record) a.record.capacity ∧
    ∃ s, Trace (execute a undefinedSep) h0 (.normal s) h0 ∧
      Trace (stringify a receiver) h0 (.normal (string s)) h0 ∧
      Trace (convert a) h0 (.normal (string s)) h0 ∧ Printable s

theorem conveyed_iff : Convey a ↔ Conveyed a :=
  and_congr Iff.rfl (and_congr found_iff (and_congr linked_iff
    (exists_congr fun _ => and_congr execute_iff (and_congr stringify_iff
      (and_congr convert_iff printable_iff)))))

end JsProof.Test262.TypedWindowDiffComposition
