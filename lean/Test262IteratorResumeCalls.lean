import Test262IteratorResumeRuntime

/-!
Receiver-sensitive user methods and callbacks. Array inputs to
flatMap are fresh singletons. The initial values call and its iterator
remain distinct. Nested assertions run while the outer close is pending.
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

def allocate (h : Memory) (obj : Object) : Response :=
  let (i,t) := h.allocate obj
  (.normal (.object i),t)

def result (h : Memory) (v : V) (done : Bool) : Response :=
  Iteration.Helper.output root v done h

def unexpected (h : Memory) : Response :=
  match IteratorPlan.initial.extra.errors.lookup "Test262Error" with
  | none => stuck h
  | some ctor =>
    match staticRead h ctor (key "prototype") with
    | some (.object p) =>
      let (e,t) := h.allocate {prototype := some p}
      (.throwValue (.object e),t)
    | _ => stuck h

def recursiveNext (h : Memory) : Response := Id.run do
  let some h := bump h .entries | return stuck h
  let some reply := reenter h .next | return stuck h
  match reply.1 with
  | .normal _ => return stuck reply.2
  | _ => return reply

def next (h : Memory) : Body → Response
  | .fail => unexpected h
  | .emit v => allocate h {prototype := some root,properties :=
      [(valueKey,.fresh (.primitive v)),(doneKey,.fresh (.primitive (.flag false)))]}
  | .reenter => recursiveNext h
  | .loop =>
    if (data h).stopped then result h .undef true
    else match bump h .loops with
      | some z => result z .undef false
      | none => stuck h

def callback (h : Memory) (v : V) : Function → Response
  | .fail => unexpected h
  | .literal x => (.normal (.primitive x),h)
  | .identity => (.normal v,h)
  | .wrap => match Arrays.literal (some arrayProto) [some v] with
    | none => stuck h
    | some o => allocate h o
  | .inner => match (data h).inner with
    | some id => (.normal (.object id),h)
    | none => stuck h
  | .reenter => recursiveNext h

def close (h : Memory) (query : Check) : Response := Id.run do
  let some h := bump h .calls | return stuck h
  let some t := checkedReentry h query | return stuck h
  return allocate t {prototype := some root}

theorem close_nested {h query v t} (ok : close h query = (.normal v,t)) :
    ∃ h' out, bump h .calls = some h' ∧
      reenter h' query.request = some out ∧ Observes out query.expect ∧
      t.extra = out.2.extra := by
  unfold close at ok
  dsimp only [Id.run] at ok
  split at ok
  next h' changed =>
    split at ok
    next z done =>
      obtain ⟨out,hit,valid,rfl⟩ := nested_observed done
      cases ok
      exact ⟨h',out,changed,hit,valid,rfl⟩
    · cases ok
  · cases ok

def onReturn (h : Memory) : Option Check → Response
  | some query => close h query
  | none =>
    match bump h .calls with
    | some t => allocate t {prototype := some root}
    | none => stuck h

theorem plain_return {h t} (ok : bump h .calls = some t) :
    onReturn h none = allocate t {prototype := some root} := by
  rw [onReturn,ok]

def values (h : Memory) (array : ObjectId) : Response :=
  let (fn,t) := insert h (.item (h.nodes.length+2) array)
  let (p,t) := t.allocate {prototype := some iterProto,properties := [(nextKey,hidden fn)]}
  allocate t {prototype := some p}

def item (h : Memory) (id array : ObjectId) : Response := Id.run do
  if (data h).arrayDone.contains id then return result h .undef true
  if staticRead h array Assign.lengthKey ≠ some (.primitive (.number (.ofNat 1))) then
    return stuck h
  let some v := staticRead h array (Assign.indexKey 0) | return stuck h
  let h := save h {(data h) with arrayDone := id::(data h).arrayDone}
  return result h v false

def nullary (h : Memory) (receiver : ObjectId) : Code → Response
  | .next i b => if receiver = i then next h b else stuck h
  | .close i check => if receiver = i then onReturn h check else stuck h
  | .stop i =>
    if receiver = i then result (save h {(data h) with stopped := true}) .undef true
    else stuck h
  | .values => values h receiver
  | .item i array => if receiver = i then item h i array else stuck h
  | _ => stuck h

def call : Calls (Iteration.Helper.Cell Registers) := fun fn self args h =>
  match (data h).methods.lookup fn,self,args with
  | some (.callback code),.primitive .undef,[v,.primitive (.number _)] => callback h v code
  | some code,.object i,[] => nullary h i code
  | _,_,_ => stuck h

def hooks : Hooks (Iteration.Helper.Cell Registers) :=
  ⟨call,fun h fn => ((data h).methods.lookup fn).isSome⟩

def context : Iteration.Guard.Context (Iteration.Helper.Cell Registers) :=
  ⟨hooks,Symbols.Constant.toPrimitive.id,fun _ => none,fun h =>
    (.undef,save h {(data h) with invalid := true})⟩
end JsProof.Test262.IteratorResume
