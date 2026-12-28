import Test262IteratorResumeRead

/-!
The helper's state is visible to synchronous re-entry. Result objects
are read via ordinary property lookup. Global counters model observable
updates in a fresh Script realm. The grammar excludes all other accesses
to the corresponding global properties.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResume
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Phase Request Op Cursor)

inductive Code where
  | next (owner : ObjectId) (body : Body)
  | close (owner : ObjectId) (query : Option Check)
  | stop (owner : ObjectId)
  | callback (fn : Function)
  | values
  | item (owner array : ObjectId)

structure Registers where
  counts : List (Counter × Number) := []
  methods : List (ObjectId × Code) := []
  outer : Option ObjectId := none
  inner : Option ObjectId := none
  helper : Option ObjectId := none
  cursor : Option Cursor := none
  arrayDone : List ObjectId := []
  stopped : Bool := false
  invalid : Bool := false

abbrev Memory := Iteration.Helper.Memory Registers
abbrev Response := Iteration.Helper.Answer Registers

def data (h : Memory) := h.extra.data

def save (h : Memory) (d : Registers) : Memory :=
  {h with extra := {h.extra with data := d}}

def stuck (h : Memory) : Response := (.typeError,save h {(data h) with invalid := true})

def root := IteratorPlan.initial.nodes.length
def nextFn := root+1
def returnFn := root+2
def helperProto := root+3
def valuesFn := root+4
def arrayProto := root+5

def helperObject : Object := {prototype := some iterProto,properties :=
  [(nextKey,hidden nextFn),(returnKey,hidden returnFn)]}

def arrayObject : Object := {prototype := some root,properties :=
  [(.symbol Symbols.Constant.iterator.id,hidden valuesFn)]}

def counters : Style → List (Counter × Number)
  | .direct => [(.calls,.posZero)]
  | .derived => [(.entries,.posZero)]
  | .generator => [(.entries,.posZero),(.loops,.posZero)]

def initial (style : Style) : Memory :=
  ⟨IteratorPlan.initial.nodes ++ [{},{},{},helperObject,{},arrayObject],
    ⟨.suspendedStart,{counts := counters style,methods := [(valuesFn,.values)]}⟩⟩

def insert (h : Memory) (c : Code) : ObjectId × Memory :=
  let (id,t) := h.allocate {}
  (id,save t {(data t) with methods := (id,c)::(data t).methods})

def bump (h : Memory) (counter : Counter) : Option Memory := do
  let n ← (data h).counts.lookup counter
  let m ← Compound.ArithmeticNumber.sum n (.ofNat 1)
  return save h {(data h) with counts := (counter,m)::(data h).counts}

def helperMatches (h : Memory) (q : Request) : Bool :=
  match (data h).helper with
  | none => false
  | some id =>
    let (k,fn) := match q with
      | .next => (nextKey,nextFn)
      | .leave => (returnKey,returnFn)
    decide (staticRead h id k = some (.object fn))

def satisfies (out : Response) (expected : Expect) : Bool :=
  match out.1,expected with
  | .typeError,.typeError => true
  | .normal (.object i),.value v d =>
    decide (staticRead out.2 i valueKey = some (.primitive v) ∧
      staticRead out.2 i doneKey = some (.primitive (.flag d)))
  | _,_ => false

def Observes (out : Response) (expected : Expect) :=
  (data out.2).invalid = false ∧ satisfies out expected = true

def validated (out : Response) (e : Expect) :=
  (!(data out.2).invalid && satisfies out e)

theorem validated_iff {out e} : validated out e = true ↔ Observes out e := by
  rw [validated,Bool.and_eq_true]
  unfold Observes
  cases (data out.2).invalid <;> exact ⟨fun h => ⟨(by cases h.1 <;> rfl),h.2⟩,
    fun h => ⟨(by cases h.1 <;> rfl),h.2⟩⟩

theorem read_result {h i v d} (ok : Observes (.normal (.object i),h) (.value v d))
    (ops : Calls (Iteration.Helper.Cell Registers)) :
    Get ops h i valueKey (.object i) h.nodes.length (.normal (.primitive v),h) ∧
    Get ops h i doneKey (.object i) h.nodes.length (.normal (.primitive (.flag d)),h) := by
  have eq : staticRead h i valueKey = some (.primitive v) ∧
      staticRead h i doneKey = some (.primitive (.flag d)) := of_decide_eq_true ok.2
  exact ⟨IteratorPlan.static_get eq.1 ops,IteratorPlan.static_get eq.2 ops⟩

def reenter (h : Memory) (q : Request) : Option Response := do
  guard (helperMatches h q)
  Iteration.Helper.immediate root h q

theorem reentered {h q out} (ok : reenter h q = some out)
    (m : Iteration.Helper.Machine Registers) (eq : m.prototype = root) :
    helperMatches h q = true ∧ Iteration.Helper.Resumed m h q out := by
  obtain ⟨_,hit,ran⟩ := unpack ok
  refine ⟨guarded hit,Iteration.Helper.immediate_sound ?_⟩
  rw [eq]
  exact ran

def checkedReentry (h : Memory) (q : Check) : Option Memory := do
  let out ← reenter h q.request
  guard (validated out q.expect)
  return out.2

theorem nested_observed {h t q} (ok : checkedReentry h q = some t) :
    ∃ out, reenter h q.request = some out ∧ Observes out q.expect ∧ t = out.2 := by
  obtain ⟨out,hit,tail⟩ := unpack ok
  obtain ⟨_,yes,eq⟩ := unpack tail
  cases eq
  exact ⟨out,hit,validated_iff.mp (guarded yes),rfl⟩
end JsProof.Test262.IteratorResume
