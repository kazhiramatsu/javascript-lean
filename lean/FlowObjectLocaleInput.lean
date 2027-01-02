import FlowObjectLocaleMethod
import FlowClassRemove

/-! A global binding must be a writable data entry. Own access on the
locale function can trigger a getter. An ordinary deletion is compiled
independently and subsequent commands receive the resulting heap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocaleComposition
open ObjectLocale
open Objects (ObjectId Object Key)
open GeneratorMeta (V key str flag)
open Flow.Linear (Code machine effect sequence require require_eq fetch lookup_eq continue_eq
  store store_trace store_iff)
open Flow.Effect (Implements)
variable {h t u : World} {v : V} {id : ObjectId} {args : List V}
  {strict helper locale : Bool} {source : Receiver} {p : ObjectLocale.Program}
open Flow.Linear (effect_of_implements store_read store_lookup store_require)
open Flow.OrdinaryAccess (remove remove_iff)

def declare (name : String) : Code World Unit := .read fun h =>
  fetch (h.node globalId) fun o =>
  require (binding name && o.extensible && (o.own (key name)).isNone) <|
  .write (h.setNode globalId (o.put (key name) (.data .undef true true false))) (.done ())

theorem declare_eq (name h) : store (declare name) h = reserve h name := by
  rw [declare,store_read,reserve]
  apply store_lookup
  intro o
  rw [store_require]
  rfl

def save (name : String) (v : V) : Code World Unit := .read fun h =>
  fetch (h.node globalId) fun o =>
    match o.own (key name) with
    | some (.data _ true true false) =>
      .write (h.setNode globalId (o.put (key name) (.data v true true false))) (.done ())
    | _ => .blocked "not a writable global slot"

theorem save_eq (name v h) : store (save name v) h = put h name v := by
  unfold save put
  rw [store_read]
  apply store_lookup
  intro o
  cases o.own (key name) with
  | none => rfl
  | some d =>
    cases d with
    | accessor => rfl
    | data x w e c => cases w <;> cases e <;> cases c <;> rfl

def value (op : Reply) : Code World V :=
  op.bind fun
    | .normal x => .done x
    | _ => .blocked "abrupt expression result"

theorem value_eq (op : Reply) (h : World) :
    effect (value op) h = (do
      let (.normal v,t) ← effect op h | none
      return (v,t)) := by
  unfold value
  rw [sequence]
  apply continue_eq
  rintro ⟨r,t⟩
  cases r <;> rfl

def readKey (k : Key) : Code World V :=
  .read fun h => require (ready h) (value (getter localeId k (.object localeId)))

theorem read_eq (k h) : effect (readKey k) h = ObjectLocale.read h k := by
  unfold readKey ObjectLocale.read
  rw [effect,require_eq,value_eq,effect_of_implements (getter_iff ..)]
  apply continue_eq
  intro _
  rfl

def expr : ObjectLocale.Expr → Code World V
  | .literal v => .done v
  | .slot x => .read fun h => fetch (ObjectLocale.lookup h x) .done
  | .call locale r => value (method locale r)
  | .kind => .read fun h => require (ready h) (.done (typeof h (.object localeId)))
  | .length => readKey lengthKey
  | .prototype => readKey (key "prototype")

theorem expr_eq (x h) : effect (expr x) h = evaluate h x := by
  cases x with
  | literal v => rfl
  | slot name => rw [expr,effect,evaluate]; exact lookup_eq (fun _ => rfl)
  | call locale r =>
    rw [expr,value_eq,method_eq,evaluate]
    apply continue_eq
    rintro ⟨result,t⟩
    cases result <;> rfl
  | kind => rw [expr,effect,require_eq,evaluate]; rfl
  | length | prototype => exact read_eq _ _

def probe (q : Probe) : Code World Bool := .read fun h =>
  require (ready h) <| fetch (h.node localeId) fun o =>
    match q with
    | .own => .done (o.own lengthKey).isSome
    | .enumerable => .done ((o.own lengthKey).any Objects.Descriptor.enumerable)
    | .remove =>
      (remove localeId lengthKey).bind fun
      | .normal true => .done true
      | _ => .blocked "length removal failed"

theorem probe_eq (q h) : effect (probe q) h = query h q := by
  unfold probe query
  rw [effect,require_eq]
  apply continue_eq
  intro _
  apply lookup_eq
  intro o
  cases q with
  | own | enumerable => rfl
  | remove =>
    dsimp only
    rw [sequence,effect_of_implements (remove_iff _ _)]
    apply continue_eq
    rintro ⟨r,t⟩
    cases r with
    | normal b => cases b <;> rfl
    | _ => rfl

end JsProof.Test262.ObjectLocaleComposition
