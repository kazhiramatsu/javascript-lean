import Test262IteratorTraceStack

/-!
Actions update the captured lexical environment. Each evaluated
generator getter allocates an independent closure over a suspended
sequence. An invalid call poisons the state even if a surrounding close
keeps an earlier exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorTrace
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Phase Request Op Cursor)

open IteratorPlan (Binding)
open Iteration (Record)

def action (h : Memory) (a : Action) : Response :=
  match bump h a.increment with
  | none => stuck h
  | some t =>
    match a.exit with
    | .raise x => raise t x
    | .empty => allocate t {prototype := some root}
    | .step d v => allocate t {prototype := some root,properties :=
        [(doneKey,.fresh (.primitive (.flag d))),(valueKey,.fresh (.primitive v))]}

def sequence (h : Memory) (id : ObjectId) (xs : List Datum) : Memory :=
  save h {(data h) with sequences := (id,xs)::(data h).sequences}

def generator (h : Memory) : Response :=
  match (data h).generator with
  | none => stuck h
  | some xs =>
    let (id,h) := insert h .advance
    (.normal (.object id),sequence h id xs)

def advance (h : Memory) (fn : ObjectId) : Response :=
  match (data h).sequences.lookup fn with
  | none => stuck h
  | some [] => result h .undef true
  | some (v::vs) => result (sequence h fn vs) (.primitive v) false

theorem suspended {h fn v vs} (next : (data h).sequences.lookup fn = some (v::vs)) :
    (data (advance h fn).2).sequences.lookup fn = some vs ∧
    ∃ i, (advance h fn).1 = .normal (.object i) ∧
      IteratorResult.Created (sequence h fn vs) root (.primitive v) false i (advance h fn).2 := by
  rw [advance,next]
  refine ⟨?_,_,rfl,IteratorResult.created _ _ _ _⟩
  change ((fn,vs)::(data h).sequences).lookup fn = some vs
  have same : (fn == fn) = true := Nat.beq_refl fn
  rw [List.lookup_cons,same]

def array (h : Memory) (slots : List (Option V)) : Response :=
  match Arrays.literal (some arrayProto) slots with
  | none => stuck h
  | some o => allocate h o

def callback (h : Memory) (v : V) : Callback → Response
  | .abrupt inc x => action h ⟨inc,.raise x⟩
  | .plain .empty => (.normal .undef,h)
  | .plain (.constant d) => (.normal (.primitive d),h)
  | .plain .emptyArray => array h []
  | .plain .identity => (.normal v,h)
  | .plain .wrap => array h [some v]
  | .plain .sum => stuck h

def values (h : Memory) (array : ObjectId) : Response :=
  let (fn,t) := insert h (.item (h.nodes.length+2) array)
  let (p,t) := t.allocate {prototype := some iterProto,properties := [(nextKey,hidden fn)]}
  allocate t {prototype := some p}

def item (h : Memory) (id array : ObjectId) : Response := Id.run do
  if (data h).arrayDone.contains id then return result h .undef true
  if staticRead h array Assign.lengthKey = some (.primitive (.number (.ofNat 0))) then
    return result h .undef true
  if staticRead h array Assign.lengthKey ≠ some (.primitive (.number (.ofNat 1))) then
    return stuck h
  let some v := staticRead h array (Assign.indexKey 0) | return stuck h
  let h := save h {(data h) with arrayDone := id::(data h).arrayDone}
  return result h v false

def hooks (call : Calls Cell) : Hooks Cell :=
  ⟨call,fun h fn => ((data h).methods.lookup fn).isSome⟩

def memberCall (call : Calls Cell) (h : Memory) (fn receiver : ObjectId) : Code → Response
  | .action a => action h a
  | .generator => generator h
  | .advance => advance h fn
  | .helper q => match dispatch (hooks call) h receiver q with
    | some out => out
    | none => stuck h
  | .values => values h receiver
  | .item i a => if receiver = i then item h i a else stuck h
  | .callback _ => stuck h

def forward (ops : Calls Cell) (fn : ObjectId) (receiver : V) (args : List V) (h : Memory) : Response :=
  match (data h).methods.lookup fn,receiver,args with
  | some code,.object i,[] => memberCall ops h fn i code
  | some (.callback f),.primitive .undef,[v,.primitive (.number _)]
  | some (.callback f),.primitive .undef,[v,_,.primitive (.number _)] => callback h v f
  | _,_,_ => stuck h

def calls : Nat → Calls Cell
  | 0 => fun _ _ _ h => stuck h
  | n+1 => forward (calls n)

theorem nested_call {h fn q i n}
    (impl : (data h).methods.lookup fn = some (.helper q))
    (ok : (data (calls (n+1) fn (.object i) [] h).2).invalid = false) :
    Dispatched (hooks (calls n)) h i q (calls (n+1) fn (.object i) [] h) := by
  have eq : calls (n+1) fn (.object i) [] h =
      memberCall (calls n) h fn i (.helper q) := by
    change forward (calls n) fn (.object i) [] h = _
    unfold forward
    rw [impl]
  rw [eq,memberCall] at ok ⊢
  cases run : dispatch (hooks (calls n)) h i q with
  | some => exact dispatch_iff.mp run
  | none => rw [run] at ok; cases ok

def call := calls 10

def context : Iteration.Guard.Context Cell :=
  ⟨hooks call,Symbols.Constant.toPrimitive.id,fun _ => none,fun h => (.undef,(stuck h).2)⟩
end JsProof.Test262.IteratorTrace
