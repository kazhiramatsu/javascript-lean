import Test262IteratorProposalStepsRealm

/-! Keep each observable call on the heap. The accessor of the
fresh result must see that result as its receiver. Calling the
iterator's return getter produces its own separate event. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorProposalSteps
open Objects
open IteratorTrace (Memory Cell Response data save stuck root arrayProto Registers)
open GeneratorMeta (V key)
open Keyed.Constructor (doneKey valueKey)

def event (h : Memory) (what : String) : Memory :=
  save h {(data h) with locals := (what,false,.undef)::(data h).locals}

def history (h : Memory) := (data h).locals.map Prod.fst

def fail (h : Memory) : Error → Response
  | .typeError => (.typeError,h)
  | .harness =>
    let (i,t) := h.allocate {prototype := some harnessProto}
    (.throwValue (.object i),t)

def objectResult (h : Memory) (fields : List (Key × Descriptor)) : Response :=
  let (i,t) := h.allocate {prototype := some root,properties := fields}
  (.normal (.object i),t)

def returned (h : Memory) : Step → Response
  | .onRead e => fail (event h "read") e
  | .onCall e => fail (event h "call") e
  | .nullResult => (.normal (.primitive .null),event h "call")
  | .doneGetter _ n =>
    objectResult (event h "call") [(doneKey,.accessor (some accessFn) none true true),
      (valueKey,.fresh (.primitive (.number (.ofNat n))))]
  | .valueGetter done _ =>
    objectResult (event h "call") [(doneKey,.fresh (.primitive (.flag done))),
      (valueKey,.accessor (some accessFn) none true true)]

def readResult (h : Memory) (self : V) (body : Step) : Response :=
  if self = .object (h.nodes.length - 1) then
    match body with
    | .doneGetter err _ => fail (event h "done") err
    | .valueGetter _ err => fail (event h "value") err
    | _ => stuck h
  else stuck h

def hooks (a : Form) (i : ObjectId) : Assignment.Closing.Hooks Cell where
  callable _ fn := fn == advanceFn || fn == accessFn || fn == closeFn
  call fn self args h :=
    if args ≠ [] then stuck h
    else if fn = accessFn then readResult h self a.body
    else if self ≠ .object i then stuck h
    else if fn = advanceFn then returned h a.body
    else if fn = closeFn then
      match a.close with
      | some err => fail (event h "close") err
      | none => stuck h
    else stuck h

def context (a : Form) (i : ObjectId) : Iteration.Guard.Context Cell :=
  {IteratorInputs.context with hooks := hooks a i}

def machine (a : Form) (i : ObjectId) (r : Iteration.Record) :
    Iteration.Proposal.Group.Machine Registers :=
  ⟨hooks a i,r,arrayProto,root⟩

def events : Step → List String
  | .onRead _ => ["read"]
  | .onCall _ | .nullResult | .valueGetter true _ => ["call"]
  | .doneGetter _ _ => ["done","call"]
  | .valueGetter false _ => ["value","call"]

theorem no_close (s : Step) : (events s).contains "close" = false := by
  cases s with
  | valueGetter b => cases b <;> rfl
  | _ => rfl

theorem closes_observable (a : Form) (i : ObjectId) (h : Memory) {err}
    (has : a.close = some err) :
    history ((hooks a i).call closeFn (.object i) [] h).2 = "close" :: history h := by
  dsimp only [hooks]
  rw [has]
  simp only [ne_eq,not_true_eq_false,ite_false,ite_true]
  cases err <;> rfl

end JsProof.Test262.IteratorProposalSteps
