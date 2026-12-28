import Test262IteratorIndexedRealm

/-!
Run each next against the current source. Check that its inherited
method belongs to the Array iterator prototype and guard the private
slot on the receiver. Primitive comparisons preserve SameValue at
zero and NaN. The only observable nested arrays are entry pairs.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorIndexed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)

abbrev Engine := Indexed.Ops StringScripts.State
abbrev Exit := Objects.Completion ObjectId
def ordinary : Engine := Indexed.plain layout

def request (ops : Engine) (s : State) (receiver : ObjectId) : Option (Exit × Level) := do
  guard (inherited s.active receiver)
  if accepts s.id (.object receiver) then
    let (i,w) ← Indexed.next ops s.active
    return (.normal i,w)
  return (.typeError,s.active)

theorem requested {ops s i j w} (ok : request ops s i = some (.normal j,w)) :
    Get getter s.active.heap i nextKey (.object i) s.active.heap.nodes.length
      (.normal (.object base.nextId),s.active.heap) ∧
    i = s.id ∧ Indexed.Step ops s.active (j,w) := by
  obtain ⟨_,seen,rest⟩ := unpack ok
  refine ⟨method_found (guarded seen),?_⟩
  dsimp only at rest
  split at rest
  next yes =>
    obtain ⟨⟨_,_⟩,ran,eq⟩ := unpack rest
    cases eq
    exact ⟨Value.object.inj (IteratorObjects.accepts_iff.mp yes),Indexed.step_iff.mp ran⟩
  · cases rest

theorem unbranded {ops s i u} (ok : request ops s i = some (.typeError,u)) :
    Get getter s.active.heap i nextKey (.object i) s.active.heap.nodes.length
      (.normal (.object base.nextId),s.active.heap) ∧ i ≠ s.id ∧ u = s.active := by
  obtain ⟨_,seen,rest⟩ := unpack ok
  refine ⟨method_found (guarded seen),?_⟩
  dsimp only at rest
  split at rest
  next =>
    obtain ⟨⟨_,_⟩,_,eq⟩ := unpack rest
    cases eq
  next no =>
    cases rest
    exact ⟨fun eq => no (IteratorObjects.accepts_iff.mpr (congrArg Value.object eq)),rfl⟩

def store (s : State) (w : Level) (keep : Bool) (id : ObjectId) : State :=
  {s with active := w,result := if keep then some id else s.result}

def move (ops : Engine) (s : State) (keep : Bool) : Option State := do
  let (.normal j,t) ← request ops s s.id | none
  return store s t keep j

theorem moved {ops s keep z} (ok : move ops s keep = some z) :
    ∃ j t, request ops s s.id = some (.normal j,t) ∧
      Indexed.Step ops s.active (j,t) ∧ z = store s t keep j := by
  obtain ⟨⟨exit,t⟩,asked,eq⟩ := unpack ok
  cases exit with
  | normal j => cases eq;exact ⟨_,_,asked,(requested asked).2.2,rfl⟩
  | _ => cases eq

theorem agreed {s keep z} (ok : move ordinary s keep = some z) :
    ∃ j t, Indexed.resume25 layout s.active = some (j,t) ∧ z = store s t keep j := by
  obtain ⟨_,_,_,ran,eq⟩ := moved ok
  exact ⟨_,_,Indexed.pure_step.mpr ran,eq⟩

def replace (s : State) (h : World) : State := {s with active := {s.active with heap := h}}

def push (s : State) (v : Datum) : Option State := do
  let h := s.active.heap
  guard (decide (staticRead h s.src (key "push") = some (.object pushId)))
  return replace s (← Iteration.Append.push h s.src [.primitive v])

theorem pushed {s v z} (ok : push s v = some z) :
    Get getter s.active.heap s.src (key "push") (.object s.src) s.active.heap.nodes.length
      (.normal (.object pushId),s.active.heap) ∧
    z.active.cursor = s.active.cursor ∧
    ∃ n, Iteration.Append.Executes s.active.heap
      (ArrayEnds.insert s.src n n [.primitive v]).script z.active.heap := by
  obtain ⟨_,seen,rest⟩ := unpack ok
  obtain ⟨t,ran,eq⟩ := unpack rest
  cases eq
  obtain ⟨_,n,_,_,_,plan⟩ := Iteration.Append.plan ran
  exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded seen)) _,rfl,n,plan⟩

theorem push_after_end {s v z} (ok : push s v = some z)
    (done : s.active.cursor.source = none) (ops : Engine) :
    Indexed.next ops z.active = some (Indexed.finish ops.proto z.active) := by
  apply Indexed.step_iff.mpr
  apply Indexed.Step.completed
  rw [(pushed ok).2.1,done]

def inside (h : World) (i : ObjectId) (k : Key) : Option V := do
  let .object pair ← staticRead h i valueKey | none
  staticRead h pair k

def field (h : World) (i : ObjectId) : Field → Option V
  | .value => staticRead h i valueKey
  | .done => staticRead h i doneKey
  | .length => inside h i Assign.lengthKey
  | .item n => inside h i (Assign.indexKey n)

theorem nested {h i k v} (ok : inside h i k = some v) :
    ∃ j, Get getter h i valueKey (.object i) h.nodes.length (.normal (.object j),h) ∧
      Get getter h j k (.object j) h.nodes.length (.normal v,h) := by
  obtain ⟨a,hit,rest⟩ := unpack ok
  cases a with
  | object j => exact ⟨j,IteratorPlan.static_get hit _,IteratorPlan.static_get rest _⟩
  | _ => cases rest

def observe (s : State) (f : Field) (v : Datum) : Option State := do
  let j ← s.result
  guard (decide (field s.active.heap j f = some (.primitive v)))
  return s

theorem observed {s f v z} (ok : observe s f v = some z) :
    z = s ∧ ∃ j, s.result = some j ∧ field s.active.heap j f = some (.primitive v) := by
  obtain ⟨j,result,rest⟩ := unpack ok
  obtain ⟨_,seen,eq⟩ := unpack rest
  cases eq
  exact ⟨rfl,j,result,of_decide_eq_true (guarded seen)⟩

def run (s : State) : Command → Option State
  | .next save => move ordinary s save
  | .push v => push s v
  | .check f v => observe s f v

def execute (s : State) : List Command → Option State
  | [] => some s
  | c::cs => do execute (← run s c) cs

inductive Steps : State → List Command → State → Prop where
  | stop : Steps s [] s
  | next : move ordinary s k = some t → Steps t cs z → Steps s (.next k::cs) z
  | push : IteratorIndexed.push s v = some t → Steps t cs z → Steps s (.push v::cs) z
  | check : observe s f v = some t → Steps t cs z → Steps s (.check f v::cs) z

theorem steps_iff {s cs z} : execute s cs = some z ↔ Steps s cs z := by
  constructor
  · intro ok
    induction cs generalizing s with
    | nil => cases ok;exact .stop
    | cons c cs ih =>
      obtain ⟨_,one,rest⟩ := unpack ok
      cases c with
      | next => exact .next one (ih rest)
      | push => exact .push one (ih rest)
      | check => exact .check one (ih rest)
  · intro ok
    induction ok with
    | stop => rfl
    | next first _ ih | push first _ ih | check first _ ih => exact repack first ih
end JsProof.Test262.IteratorIndexed
