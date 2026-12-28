import Test262IteratorGuardRealm

/-!
Concrete hooks for IteratorClose and ToNumber. The same object identity
is required for each valueOf access and method call. All admitted
generators terminate before invoking a consumer callback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorGuard
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Callback)
open Iteration.Guard (Edition Need)
open IteratorPlan (staticRead iterProto hidden)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)

def record (h : Memory) (s : Text) : Memory :=
  match h.extra.effects with
  | some rev => {h with extra := {h.extra with effects := some (s::rev)}}
  | none => {h with extra := {h.extra with invalid := true}}

def valueOf (h : Memory) : ConversionBody → Response
  | .getError x | .throwError x => raise h x
  | .log s term =>
    let h := record h s
    match termValue term with
    | some v => (.normal v,h)
    | none => stuck h
  | .logFunction s =>
    let (fn,h) := install (record h s) (.callback .emptyArray)
    (.normal (.object fn),h)

def response (h : Memory) (v : V) (done : Bool) : Response :=
  let (id,t) := IteratorResult.create h rootProto v done
  (.normal (.object id),t)

def generatorStep (h : Memory) (id : ObjectId) (close : Bool) : Response :=
  match h.extra.bodies.lookup id with
  | none => stuck h
  | some state =>
    let t := {h with extra := {h.extra with bodies := (id,none)::h.extra.bodies}}
    match close,state with
    | false,some v => response t (.primitive v) false
    | _,_ => response t .undef true

def finish (h : Memory) : Response :=
  if h.extra.closed.isSome then
    let h := {h with extra := {h.extra with closed := some true}}
    let (i,t) := h.allocate {prototype := some rootProto}
    (.normal (.object i),t)
  else stuck h

def getter (h : Memory) (id : ObjectId) (label : Text) : Response :=
  let (fn,h) := install (record h label) (.immediate id)
  (.normal (.object fn),h)

def immediate (h : Memory) : Response :=
  let (id,t) := h.allocate {prototype := some rootProto,properties :=
    [(doneKey,.fresh (.primitive (.flag true))),(valueKey,.fresh .undef)]}
  (.normal (.object id),t)

def dispatch (h : Memory) (i : ObjectId) : Code → Response
  | .throwing => raise h "Test262Error"
  | .valueOf owner b => if i = owner then valueOf h b else stuck h
  | .gen owner closing => if i = owner then generatorStep h i closing else stuck h
  | .closeFlag owner => if i = owner then finish h else stuck h
  | .logGetter owner s => if i = owner then getter h i s else stuck h
  | .immediate owner => if i = owner then immediate h else stuck h
  | .callback _ => stuck h

def call : Calls Registers := fun fn receiver args h =>
  match receiver,args,h.extra.closures.lookup fn with
  | .object i,[],some code => dispatch h i code
  | _,_,_ => stuck h

def hooks : Hooks Registers := ⟨call,fun h fn => (h.extra.closures.lookup fn).isSome⟩

def context : Iteration.Guard.Context Registers :=
  ⟨hooks,Symbols.Constant.toPrimitive.id,fun _ => none,fun h => allocateError h "RangeError"⟩

theorem callback_does_not_run {h : Memory} {i body} :
    (dispatch h i (.callback body)).2.extra.invalid = true := rfl

theorem one_entry {h : Memory} {label : Text} {rev : List Text}
    (declared : h.extra.effects = some rev) :
    (record h label).extra.effects = some (label::rev) := by
  rw [record,declared]

theorem flag_set {h : Memory} {b}
    (declared : h.extra.closed = some b) :
    (finish h).2.extra.closed = some true := by
  rw [finish,declared]
  rfl

theorem generator_result {h : Memory} {id : ObjectId} {v}
    (suspended : h.extra.bodies.lookup id = some (some v)) :
    ∃ i t, generatorStep h id false = (.normal (.object i),t) ∧
      t.extra.bodies.lookup id = some none ∧
      Get call t i valueKey (.object i) 1 (.normal (.primitive v),t) ∧
      Get call t i doneKey (.object i) 1 (.normal (.primitive (.flag false)),t) := by
  rw [generatorStep,suspended]
  let z := {h with extra := {h.extra with bodies := (id,none)::h.extra.bodies}}
  refine ⟨_,_,rfl,?_,(IteratorResult.created z rootProto (.primitive v) false).reads call⟩
  change List.lookup id ((id,none)::h.extra.bodies) = _
  rw [List.lookup]
  rw [show (id == id) = true from Nat.beq_refl id]

theorem nonobject_first (ed : Edition) (need : Need) (h : Memory) (arg : V) (d : Datum) :
    Iteration.Guard.enter context ed need h arg (.primitive d) = some (.typeError,h) := rfl
end JsProof.Test262.IteratorGuard
