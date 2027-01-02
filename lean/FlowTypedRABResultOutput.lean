import FlowTypedRABResultInvoke

/-! Recompute each mapped value from the corresponding originally
recorded input. A shared prefix cannot hide missing or trailing cells. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeResults
open TypedRABResult (Operation Query callback inputs result plan Reads StoredResult Order Equality)
open TypedRABCallback (Memory initial sink)
open IteratorRegrow (Views)
open IteratorResize (Buffer Region Image)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow.Callback
open Flow (Runs)
open Objects.ArrayCallback (Trail)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Values (Datum)
open GeneratorMeta (V)
open TypedArrayResize (format)
open ByteConversions (Column atIndex)
open DataViewFlow (Trace)
variable {q : Query} {op : Operation} {vs : Views} {e : Element} {le big derived : Bool}
  {b : Block} {r : Region} {s : Buffer} {i n : Nat} {xs ys : Column}
  {t : Trail TypedRABCallback.State}
open TypedArrayFactoryComposition (required followed)
open IteratorStable (increment numbers)

def pairs : Column → Column → Code Unit Unit
  | [],[] => .done ()
  | d::ds,x::xs => require (increment d = some x) (pairs ds xs)
  | [],_::_ | _::_,[] => .blocked "unequal lengths"

def Aligned (xs ys : Column) := xs.length = ys.length ∧
  ∀ i d, atIndex xs i = some d → ∃ x, increment d = some x ∧ atIndex ys i = some x

theorem pairs_iff : Trace (pairs xs ys) () () () ↔ Aligned xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => ⟨rfl,fun _ _ miss => nomatch miss⟩,
        fun _ => Flow.VM.execution_iff.mpr .done⟩
    | cons => exact ⟨(fun h => by cases Flow.VM.execution_iff.mp h),fun h => nomatch h.1⟩
  | cons d ds ih =>
    cases ys with
    | nil => exact ⟨(fun h => by cases Flow.VM.execution_iff.mp h),fun h => nomatch h.1⟩
    | cons x xs =>
      rw [pairs,required,ih]
      constructor
      · rintro ⟨add,len,slots⟩
        refine ⟨congrArg Nat.succ len,?_⟩
        intro i w read
        cases i with
        | zero => cases read;exact ⟨x,add,rfl⟩
        | succ i => exact slots i w read
      · rintro ⟨len,slots⟩
        obtain ⟨_,add,read⟩ := slots 0 d rfl
        cases read
        exact ⟨add,Nat.succ.inj len,fun i w hit => slots (i+1) w hit⟩

def converted (xs ys : Column) : Code Unit Unit :=
  (isolate IteratorResizeCallback.initial (ResizeStable.normalize xs)).bind fun z =>
    require (z.1 = ys) (.done ())

theorem converted_iff : Trace (converted xs ys) () () () ↔ numbers xs = some ys := by
  rw [Trace,Flow.VM.execution_iff,converted,Runs.bind_iff]
  constructor
  · rintro ⟨⟨ds,h⟩,_,read,verified⟩
    have eq := Flow.Linear.runs_iff.mp (Flow.Linear.isolate_iff.mp read).1
    have same : ds = ys := (require_iff.mp verified).1
    cases same
    rw [ResizeStable.normalized] at eq
    cases seen : numbers xs <;> rw [seen] at eq <;> cases eq
    rfl
  · intro eq
    refine ⟨(ys,IteratorResizeCallback.initial),(),Flow.Linear.isolate_iff.mpr ⟨?_,rfl⟩,
      require_iff.mpr ⟨rfl,.done⟩⟩
    rw [Flow.Linear.runs_iff,ResizeStable.normalized,eq];rfl

def verify (n : Nat) (xs : Column) (t : Trail TypedRABCallback.State) :
    Operation → Code Unit Unit
  | .mapping => require ((inputs t).length = n) <|
    (converted (inputs t) xs).bind fun _ => pairs (inputs t) (result t)
  | .filtering => require ((result t).length ≤ n) (converted (result t) xs)

theorem verify_iff : Trace (verify n xs t op) () () () ↔ Equality op n xs t := by
  cases op with
  | filtering => rw [verify,required,converted_iff,Equality]
  | mapping =>
    rw [verify,required,followed,converted_iff,pairs_iff,Equality]
    exact ⟨fun ⟨len,seen,eq,inc⟩ => ⟨len,eq.symm.trans len,seen,inc⟩,
      fun ⟨a,b,seen,inc⟩ => ⟨a,seen,a.trans b.symm,inc⟩⟩

end JsProof.Test262.ResizeResults
