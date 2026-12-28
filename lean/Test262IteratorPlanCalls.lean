import Test262IteratorPlanRealm

/-!
Explicit zero-argument method and accessor dispatch with receiver
checks, result and exception allocation, and observable close counts.
An unmodelled operation poisons the transition, even when superseded by
a throw completion in IteratorClose.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorPlan
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration (Record Demand)

def stuck (h : Memory) : Response :=
  (.typeError,{h with extra := {h.extra with invalid := true}})

def event (h : Memory) (e : Event) : Memory :=
  {h with extra := {h.extra with trace := e::h.extra.trace}}

def raise (h : Memory) (x : String) : Response :=
  match h.extra.errors.lookup x with
  | none => stuck h
  | some fn =>
    match instanceOf h fn with
    | none => stuck h
    | some (i,t) => (.throwValue (.object i),t)

theorem raised_fresh {h x i t}
    (ok : raise h x = (.throwValue (.object i),t)) :
    ∃ ctor p, h.extra.errors.lookup x = some ctor ∧
      staticRead h ctor (key "prototype") = some (.object p) ∧
      h.node i = none ∧ t.node i = some {prototype := some p} := by
  unfold raise at ok
  split at ok
  · cases ok
  next fn look =>
    split at ok
    · cases ok
    next j u create =>
      cases ok
      obtain ⟨p,seen,result⟩ := unpack create
      obtain ⟨v,eq,shape⟩ := unpack seen
      cases v with
      | object =>
        cases shape
        cases result
        exact ⟨fn,p,look,eq,h.allocate_fresh {prototype := some p},
          h.node_allocate {prototype := some p}⟩
      | _ => cases shape

def produce (h : Memory) (checksDone : Bool) (err : String) (data : V) : Response :=
  let (getter,t) := install h (.property (h.nodes.length+1) checksDone err)
  let desc := Descriptor.accessor (some getter) none true true
  let fields :=
    if checksDone then [(doneKey,desc),(valueKey,.fresh data)]
    else [(doneKey,.fresh data),(valueKey,desc)]
  let (i,t) := t.allocate {properties := fields}
  (.normal (.object i),t)

def next (h : Memory) : Body → Response
  | .getter x => raise (event h .getNext) x
  | .abrupt x => raise (event h .callNext) x
  | .primitive v => (.normal (.primitive v),event h .callNext)
  | .doneGetter x v => produce (event h .callNext) true x (.primitive v)
  | .valueGetter d x => produce (event h .callNext) false x (.primitive (.flag d))

def inc (h : Memory) : Option Memory := do
  let n ← h.extra.counter
  let value ← Compound.ArithmeticNumber.sum n (.ofNat 1)
  return {h with extra := {h.extra with counter := some value}}

def close (h : Memory) : Closer → Response
  | .abrupt x => raise (event h .callReturn) x
  | .count =>
    let h := event h .callReturn
    match inc h with
    | none => stuck h
    | some t =>
      let (i,t) := t.allocate {}
      (.normal (.object i),t)

def dispatch (self : ObjectId) (h : Memory) : Code → Response
  | .next b => if h.extra.active = some self then next h b else stuck h
  | .finish c => if h.extra.active = some self then close h c else stuck h
  | .property owner check x =>
    if owner = self then raise (event h (if check then .getDone else .getValue)) x else stuck h

def forward (h : Memory) (receiver : V) (args : List V) (closure : Option Code) : Response :=
  match receiver,args,closure with
  | .object i,[],some code => dispatch i h code
  | _,_,_ => stuck h

def call : Calls Registers := fun fn receiver args h =>
  forward h receiver args (h.extra.code.lookup fn)

def hooks : Hooks Registers := ⟨call,fun h fn => (h.extra.code.lookup fn).isSome⟩

theorem called_nullary {h fn v args} (ok : (call fn v args h).2.extra.invalid = false) :
    ∃ self code, v = .object self ∧ args = [] ∧ h.extra.code.lookup fn = some code ∧
      call fn v args h = dispatch self h code := by
  change (forward h v args (h.extra.code.lookup fn)).2.extra.invalid = false at ok
  cases v with
  | primitive => cases ok
  | symbol => cases ok
  | object i =>
    cases args with
    | cons => cases ok
    | nil =>
      cases found : h.extra.code.lookup fn with
      | none => rw [found] at ok; cases ok
      | some code =>
        refine ⟨i,code,rfl,rfl,rfl,?_⟩
        change forward h (.object i) [] (h.extra.code.lookup fn) = _
        rw [found]
        rfl

theorem returned_once {h t value}
    (hit : close h .count = (.normal value,t)) :
    ∃ n sum, h.extra.counter = some n ∧
      Compound.ArithmeticNumber.sum n (.ofNat 1) = some sum ∧
      t.extra.counter = some sum ∧ t.extra.trace = .callReturn :: h.extra.trace := by
  rw [close] at hit
  dsimp only at hit
  split at hit
  · cases hit
  next z ok =>
    obtain ⟨n,count,ok⟩ := unpack ok
    obtain ⟨v,add,set⟩ := unpack ok
    cases set
    cases hit
    exact ⟨n,v,count,add,rfl,rfl⟩
end JsProof.Test262.IteratorPlan
