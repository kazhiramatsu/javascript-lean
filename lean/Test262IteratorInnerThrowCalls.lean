import Test262IteratorInnerThrowRealm

/-! Calls and accessor invocations are distinguished by function
and receiver identity. The close lemma covers all three failure
sites, retaining the original exception and the finalizer's heap. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorInnerThrow
open Objects
open GeneratorMeta (V)
open IteratorTrace (Memory Cell Response root stuck allocate)
open IteratorInputs (userNext callback)
open IteratorClosure (userReturn on closedKey)
open IteratorLazy (getter isGetter)
open Keyed.Constructor (nextKey doneKey valueKey)
open ArrayCallback (indexValue)
open Iteration.Helper (Point Cursor Closure Reaches)

def outerStep (h : Memory) (n : Nat) : Response :=
  allocate h {prototype := some root, properties :=
    [(doneKey,.fresh (on false)),(valueKey,.fresh (indexValue n))]}

def innerStep (h : Memory) (err : ObjectId) : Site → Response
  | .advance => raise h err
  | .done => IteratorLazy.abrupt h doneKey
  | .value =>
    let (fn,t) := h.allocate IteratorShape.ordinaryFunction
    allocate t {prototype := some root, properties :=
      [(doneKey,.fresh (on false)),(valueKey,getter fn)]}

def getterOn (h : Memory) (id fn : ObjectId) : Site → Bool
  | .advance => false
  | .done => isGetter h id fn .done
  | .value => isGetter h id fn .value

def map (h : Memory) (cls : ObjectId) : Response :=
  match IteratorAdapt.instantiate h cls true with
  | some (id,t) => (.normal (.object id),t)
  | none => stuck h

theorem mapped {h cls i t} (ok : map h cls = (.normal (.object i),t)) :
    ∃ p, (∀ op : Calls Cell, Get op h cls (GeneratorMeta.key "prototype") (.object cls)
        h.nodes.length (.normal (.object p),h)) ∧ h.node i = none ∧
        t.node i = some {prototype := some p} := by
  unfold map at ok
  split at ok
  next created => cases ok; exact IteratorAdapt.instantiated created
  · cases ok

def invoke (l : Layout) (p : Program) : Calls Cell := fun fn self args h =>
  if fn == userReturn then
    if self = .object l.outer ∧ args = [] then IteratorLazy.finish h l.outer p.field else stuck h
  else if fn == callback then
    if self = .undef ∧ args = [indexValue p.initial,indexValue 0] then map h l.inner else stuck h
  else if !args.isEmpty then stuck h
  else match self with
    | .object id =>
      if fn == userNext && id == l.outer then outerStep h p.initial
      else if fn == IteratorStream.identityFn then IteratorStream.call IteratorShape.ordinary fn self [] h
      else if fn == l.innerNext && id != l.outer &&
          decide (IteratorPlan.staticRead h id nextKey = some (.object l.innerNext)) then
        innerStep h l.error p.site
      else if getterOn h id fn p.site then raise h l.error
      else stuck h
    | _ => stuck h

def hooks (l : Layout) (p : Program) : Assignment.Closing.Hooks Cell :=
  ⟨invoke l p,fun _ fn => fn == userReturn || fn == userNext || fn == callback ||
    fn == l.innerNext || fn == IteratorStream.identityFn⟩

def context (l : Layout) (p : Program) :=
  {IteratorInputs.context with hooks := hooks l p}

def helper (l : Layout) (p : Program) : Closure Cell :=
  ⟨hooks l p,⟨l.outer,.object userNext⟩,Symbols.Constant.iterator.id⟩

theorem finalizer (l : Layout) (p : Program) (t : Memory) :
    (hooks l p).call userReturn (.object l.outer) [] t = IteratorLazy.finish t l.outer p.field := by
  change (if Objects.Value.object l.outer = .object l.outer ∧ ([] : List V) = [] then _ else _) = _
  rw [ite_eq_left ⟨rfl,rfl⟩]

theorem close_after_failure {l : Layout} {p : Program} {h t z u : Memory} {r : Iteration.Record}
    {stage e i} (cursor : Cursor)
    (failed : Iteration.Moved (hooks l p) true r h (.failed stage (.thrown e),t))
    (got : Get (hooks l p).call t l.outer Assignment.Closing.returnKey
      (.object l.outer) t.nodes.length (.normal (.object userReturn),z))
    (returned : IteratorLazy.finish z l.outer p.field = (.normal (.object i),u)) :
    Reaches (helper l p) h ⟨cursor,some r⟩ 1 (cursor,.throwValue e,u) ∧
      ∃ v, Objects.Set IteratorTrace.call z l.outer closedKey (on p.field.write)
        (.object l.outer) z.nodes.length (.normal true,v) ∧
        allocate v {prototype := some root,properties := [(doneKey,.fresh (on true))]} =
          (.normal (.object i),u) := by
  refine ⟨.done ?_,IteratorLazy.finish_written returned⟩
  have step := Iteration.Helper.close_outer_only (f := helper l p)
    (p := ⟨cursor,some r⟩) rfl failed got
  have done : (Assignment.Closing.invoke (helper l p).hooks (helper l p).outer.iterator
      (.normal (.object userReturn),z)).2 = u := by
    change ((hooks l p).call userReturn (.object l.outer) [] z).2 = u
    rw [finalizer,returned]
  rw [done] at step
  exact step

end JsProof.Test262.IteratorInnerThrow
