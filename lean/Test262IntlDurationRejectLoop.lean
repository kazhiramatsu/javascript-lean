import Test262IntlDurationRejectProbe
import Test262IntlDurationRejectState
import ObjectArrayDenseTrace
import ObjectArrayDenseLookup

/-!
A single dense unit table drives both loops. The indexed projection sees an unchanged source and all callback triples. The correlated duration trace also retains each newly allocated computed-property bag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationReject
open Values Objects


open GeneratorMeta (V key)
open Intl.Duration (Axis Input Store fails)
open IntlUnboundMethods (API)
open ArrayCallback.Dense (buffer executes request events)
open Intl.Options (ascii)

def text (k : Axis) : V := .primitive (.text (ascii k.name))
def labels := units.map text
def parent := ({}:Object).put (key "forEach") (.data (.object 13) true false true)
def listObject := buffer (some 12) labels
def build (f : API) :=
  let a := (f.created.allocate parent).2
  let b := (a.allocate {}).2
  let c := (b.allocate listObject).2
  let d := (c.allocate {}).2
  (d.allocate {}).2
structure Layout (h : Store) : Prop where
  holder : h.node 12 = some parent
  node : h.node 14 = some listObject

theorem built (f : API) : Layout (build f) ∧ Stable f (build f) :=
  ⟨⟨rfl,rfl⟩,(((((stable f).allocate _).allocate _).allocate _).allocate _).allocate _⟩

theorem Layout.after {h} (ok : Layout h) (x : Input) : Layout (x.after h) := by
  cases x with
  | scalar => exact ok
  | bag => exact ⟨Heap.allocate_preserves ok.holder _,Heap.allocate_preserves ok.node _⟩

theorem Series.layout {f h xs u} (trace : Series f h xs u) (ok : Layout h) : Layout u := by
  induction trace with
  | stop => exact ok
  | next _ _ ih => exact ih (ok.after _)

def find (v : V) := units.find? fun k => decide (v = text k)
def Probe.callback (p : Probe) (v : V) :=
  match find v with
  | none => false
  | some k => fails (p.input k) .rangeError

theorem found (k : Axis) : find (text k) = some k := by cases k <;> rfl

theorem callbacks (p : Probe) (xs : List Axis) : (xs.map text).all p.callback = true := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons,List.all_cons,Bool.and_eq_true]
    refine ⟨?_,ih⟩
    rw [Probe.callback,found]
    exact checked _ _

def Probe.fn : Probe → ObjectId
  | .fraction => 15
  | .infinity => 16
def Probe.row (p : Probe) (k : Axis) : Trial := ⟨p.input k,.rangeError,false⟩

theorem valid (p : Probe) (xs : List Axis) : (xs.map p.row).all Trial.check = true := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons,List.all_cons,Bool.and_eq_true]
    exact ⟨checked _ _,ih⟩

structure Loop (p : Probe) (f : API) (h u : Store) : Prop where
  inherited : ∀ call, Get call h 14 (key "forEach") (.object 14) 2 (.normal (.object 13),h)
  iterations : ∀ call, ArrayCallback.Executes (ArrayCallback.Dense.ops call p.fn p.callback) h
    (request 14 p.fn) ⟨.normal .undef,h,events 14 p.fn 0 labels⟩
  count : (events 14 p.fn 0 labels).length = 10
  failures : Series f h (units.map p.row) u
  intact : Stable f u ∧ Layout u

theorem loop (p : Probe) {f h} (start : Stable f h) (keep : Layout h) : ∃ u, Loop p f h u := by
  obtain ⟨u,trace,last⟩ := series (valid p units) start
  have bound : labels.length ≤ Arrays.maxLength := by decide
  refine ⟨u,?_,fun call => executes call p.fn keep.node bound (callbacks p units),
    ArrayCallback.Dense.count ..,trace,last,trace.layout keep⟩
  intro call
  exact ArrayCallback.Dense.inherited call rfl (by decide) bound keep.node keep.holder (Object.own_put _ _ _)
end JsProof.Test262.IntlDurationReject
