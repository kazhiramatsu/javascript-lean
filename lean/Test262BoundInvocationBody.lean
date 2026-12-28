import Test262BoundInvocationExpr

/-! A target may return a value, a new Boolean object or an object
built by a sequence of ordinary writes. Each expression is evaluated
against the heap from the preceding write. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundInvocation
open Objects
open DescriptorScripts (Store V normalObject bindName)
open Values (Text)

def writeFields (i : ObjectId) (c : Context) : List (Text × Term) → Option Store
  | [] => some c.heap
  | (k,t) :: tail => do
    let v ← eval c t
    let h ← put c.heap i (.string k) v
    writeFields i {c with heap := h} tail

inductive Writes (i : ObjectId) : Context → List (Text × Term) → Store → Prop where
  | empty : Writes i c [] c.heap
  | step : eval c e = some v →
      Objects.set deny c.heap i (.string k) v (.object i) c.heap.nodes.length =
        some (.normal true,mid) →
      Writes i {c with heap := mid} tail t → Writes i c ((k,e) :: tail) t

theorem put_iff {h t : Store} {i : ObjectId} {k : Key} {v : V} :
    put h i k v = some t ↔
      Objects.set deny h i k v (.object i) h.nodes.length = some (.normal true,t) := by
  constructor
  · intro ok
    obtain ⟨⟨outcome,u⟩,done,rest⟩ := Assign.bind_some_iff.mp ok
    cases outcome with
    | normal flag => cases flag <;> cases rest; exact done
    | _ => cases rest
  · intro ok
    rw [put,ok]
    rfl

theorem writes_iff {i : ObjectId} {c : Context} {fields : List (Text × Term)} {t : Store} :
    writeFields i c fields = some t ↔ Writes i c fields t := by
  induction fields generalizing c with
  | nil =>
    constructor
    · intro eq;cases eq;exact .empty
    · intro steps;cases steps;rfl
  | cons item rest ih =>
    obtain ⟨k,e⟩ := item
    rw [writeFields]
    constructor
    · intro ok
      obtain ⟨v,value,more⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨mid,step,tail⟩ := Assign.bind_some_iff.mp more
      exact .step value (put_iff.mp step) (ih.mp tail)
    · intro ran
      cases ran with
      | step value step tail =>
        exact Assign.bind_some_iff.mpr ⟨_,value,Assign.bind_some_iff.mpr
          ⟨_,put_iff.mpr step,ih.mpr tail⟩⟩

def result (c : Context) : Body → Option (V × Store)
  | .plain t => do return (← eval c t,c.heap)
  | .boxed t => do
    let v ← eval c t
    let (.normal out,h) ← DescriptorScripts.boxedValue c.heap (.flag (Objects.Properties.truthy v))
      | none
    return (out,h)
  | .record x fields => do
    let (i,t) := c.heap.allocate normalObject
    let h ← writeFields i {c with heap := bindName t x (.object i)} fields
    return (.object i,h)

def body (fn : Function) (strict : Bool) (h : Store) (self : V) (args : List V) :
    Option (V × Store) := do
  let m ← frame strict fn h args
  result ⟨m.heap,self,m.id⟩ fn.body

def Returned (fn : Function) (strict : Bool) (h : Store) (self : V)
    (args : List V) (v : V) (t : Store) : Prop :=
  ∃ m, frame strict fn h args = some m ∧ result ⟨m.heap,self,m.id⟩ fn.body = some (v,t)

theorem body_iff {fn : Function} {strict : Bool} {h t : Store} {self v : V} {args : List V} :
    body fn strict h self args = some (v,t) ↔ Returned fn strict h self args v t :=
  Assign.bind_some_iff

theorem literal_result {c : Context} {name : String} {fields : List (Text × Term)}
    {v : V} {h : Store} (ran : result c (.record name fields) = some (v,h)) :
    ∃ i t, c.heap.allocate normalObject = (i,t) ∧ v = .object i ∧ c.heap.node i = none ∧
      Writes i {c with heap := bindName t name (.object i)} fields h := by
  obtain ⟨mid,writes,done⟩ := Assign.bind_some_iff.mp ran
  cases done
  exact ⟨_,_,rfl,rfl,c.heap.allocate_fresh normalObject,writes_iff.mp writes⟩

end JsProof.Test262.BoundInvocation
