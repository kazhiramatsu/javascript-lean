import ObjectIteratorFlattenable
import ObjectLineage

/-!
ECMA-262 (2025) §§7.4.5 and 27.1.3.2.1. GetIteratorFlattenable in
iterate-string-primitives mode and Iterator.from for ordinary prototype
chains. String exotic own properties cannot contain a symbol, so
prototype search for the iterator key starts on String.prototype,
retaining the primitive as receiver for both Get and Call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Iteration
open Values

namespace From
open Assignment.Closing (Hooks)
variable {S : Type}

structure Config where
  symbol : SymbolId
  stringProto : ObjectId
  iterProto : ObjectId
  wrapperProto : ObjectId

def textMethod (ops : Hooks S) (s : Text) : Outcome S Value → Outcome S ObjectId
  | (.normal (.object f),h) =>
    if ops.callable h f then requireObject (ops.call f (.primitive (.text s)) [] h)
    else (.typeError,h)
  | (.normal _,h) => (.typeError,h)
  | (.typeError,h) => (.typeError,h)
  | (.throwValue e,h) => (.throwValue e,h)

def obtainRecord (ops : Hooks S) (cfg : Config) (h : Heap S) : Value → Option (Outcome S Record)
  | .primitive (.text s) => do
    let got ← get ops.call h cfg.stringProto (.symbol cfg.symbol) (.primitive (.text s)) h.nodes.length
    (textMethod ops s got).bind (fun i t => direct ops t i)
  | v => flattenable ops h cfg.symbol v

def AfterText (ops : Hooks S) (s : Text) (got : Outcome S Value) (out : Outcome S Record) : Prop :=
  match textMethod ops s got with
  | (.normal i,t) => Captured ops t i out
  | (.typeError,t) => (Completion.typeError,t) = out
  | (.throwValue e,t) => (Completion.throwValue e,t) = out

def Obtained (ops : Hooks S) (cfg : Config) (h : Heap S) : Value → Outcome S Record → Prop
  | .primitive (.text s),out =>
    ∃ got, Get ops.call h cfg.stringProto (.symbol cfg.symbol)
      (.primitive (.text s)) h.nodes.length got ∧ AfterText ops s got out
  | v,out => Flattened ops h cfg.symbol v out

variable {ops : Hooks S} {cfg : Config} {h t : Heap S} {v : Value} {s : Text}
  {out : Outcome S Record}

theorem text_iff : obtainRecord ops cfg h (.primitive (.text s)) = some out ↔
    Obtained ops cfg h (.primitive (.text s)) out := by
  rw [obtainRecord,Obtained]
  constructor
  · intro ok
    obtain ⟨got,read,rest⟩ := Assign.bind_some_iff.mp ok
    refine ⟨got,get_iff.mpr read,?_⟩
    unfold AfterText
    cases hit : textMethod ops s got with
    | mk status u =>
      rw [hit] at rest
      cases status with
      | normal => exact direct_iff.mp rest
      | _ => exact Option.some.inj rest
  · rintro ⟨got,read,rest⟩
    refine Assign.bind_some_iff.mpr ⟨got,get_iff.mp read,?_⟩
    unfold AfterText at rest
    cases hit : textMethod ops s got with
    | mk status u =>
      rw [hit] at rest
      cases status with
      | normal => exact direct_iff.mpr rest
      | _ => exact congrArg some rest

theorem obtained_iff : obtainRecord ops cfg h v = some out ↔ Obtained ops cfg h v out := by
  cases v with
  | primitive d =>
    cases d with
    | text => exact text_iff
    | _ => rw [obtainRecord,Obtained] <;> first | exact flattenable_iff | intro _ bad; cases bad
  | _ => rw [obtainRecord,Obtained] <;> first | exact flattenable_iff | intro _ bad; cases bad

theorem get_string {fn i u} (hit : Get ops.call h cfg.stringProto (.symbol cfg.symbol)
    (.primitive (.text s)) h.nodes.length (.normal (.object fn),t))
    (callable : ops.callable t fn = true)
    (called : ops.call fn (.primitive (.text s)) [] t = (.normal (.object i),u)) :
    obtainRecord ops cfg h (.primitive (.text s)) = direct ops u i := by
  rw [obtainRecord,get_iff.mp hit]
  change (textMethod ops s (.normal (.object fn),t)).bind (fun i h => direct ops h i) = _
  rw [textMethod,ite_eq_left callable,called]
  rfl

structure Handle where
  id : ObjectId
  slot : Option Record

def wrap (cfg : Config) (h : Heap S) (r : Record) : Handle × Heap S :=
  let (i,t) := h.allocate {prototype := some cfg.wrapperProto}
  (⟨i,some r⟩,t)

def expose (cfg : Config) (h : Heap S) (r : Record) : Option (Outcome S Handle) := do
  let inherited ← Lineage.contains h r.iterator cfg.iterProto
  if inherited then return (.normal ⟨r.iterator,none⟩,h)
  let (wrapper,t) := wrap cfg h r
  return (.normal wrapper,t)

inductive Exposed (cfg : Config) (h : Heap S) (r : Record) : Outcome S Handle → Prop where
  | existing : Lineage.contains h r.iterator cfg.iterProto = some true →
      Exposed cfg h r (.normal ⟨r.iterator,none⟩,h)
  | wrapped {w t} : Lineage.contains h r.iterator cfg.iterProto = some false →
      wrap cfg h r = (w,t) → Exposed cfg h r (.normal w,t)

theorem exposed_iff {r ans} : expose cfg h r = some ans ↔ Exposed cfg h r ans := by
  constructor
  · intro ok
    obtain ⟨yes,path,eq⟩ := Assign.bind_some_iff.mp ok
    cases yes with
    | true => cases eq;exact .existing path
    | false => cases eq;exact .wrapped path rfl
  · intro ok
    cases ok with
    | existing found => rw [expose,found];rfl
    | wrapped missed fresh =>
      rw [expose,missed]
      cases fresh
      rfl

theorem preserves {r w z} (ok : Exposed cfg h r (.normal w,z)) :
    (Reach h r.iterator cfg.iterProto ∧ w.id = r.iterator ∧ w.slot = none ∧ z = h) ∨
    (¬ Reach h r.iterator cfg.iterProto) ∧ h.node w.id = none ∧
      z.node w.id = some {prototype := some cfg.wrapperProto} ∧ w.slot = some r := by
  cases ok with
  | existing found => exact .inl ⟨(Lineage.contains_iff found).mp rfl,rfl,rfl,rfl⟩
  | wrapped miss made =>
    cases made
    exact .inr ⟨fun p => Bool.false_ne_true ((Lineage.contains_iff miss).mpr p),
      h.allocate_fresh {prototype := some cfg.wrapperProto},h.node_allocate _,rfl⟩

def run (ops : Hooks S) (cfg : Config) (h : Heap S) (v : Value) : Option (Outcome S Handle) := do
  let r ← obtainRecord ops cfg h v
  r.bind fun record t => expose cfg t record

def Returned (ops : Hooks S) (cfg : Config) (h : Heap S) (v : Value) (ans : Outcome S Handle) :=
  ∃ got, Obtained ops cfg h v got ∧ match got with
    | (.normal r,t) => Exposed cfg t r ans
    | (.typeError,t) => (Completion.typeError,t) = ans
    | (.throwValue e,t) => (Completion.throwValue e,t) = ans

theorem run_iff {ans} : run ops cfg h v = some ans ↔ Returned ops cfg h v ans := by
  constructor
  · intro ok
    obtain ⟨⟨exit,u⟩,got,eq⟩ := Assign.bind_some_iff.mp ok
    refine ⟨_,obtained_iff.mp got,?_⟩
    cases exit with
    | normal => exact exposed_iff.mp eq
    | _ => exact Option.some.inj eq
  · rintro ⟨⟨exit,u⟩,got,eq⟩
    refine Assign.bind_some_iff.mpr ⟨_,obtained_iff.mpr got,?_⟩
    cases exit with
    | normal => exact exposed_iff.mpr eq
    | _ => exact congrArg some eq

end From

end JsProof.Objects.Iteration
