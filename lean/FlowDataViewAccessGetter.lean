import FlowDataViewBrandFile
import FlowClassOrdinaryGet
import FlowPropertiesFile
import Test262DataViewAccess

/-!
The DataView buffer accessor bypasses numeric range checks. The
numeric accessors read capacity only after a successful brand check.
These plans preserve the ambient heap for every receiver and getter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewAccessComposition
open Values Objects Objects.DataViews DataViewAccess
open TypedArrayBrands (V)
open PropertyComposition (Invocation)
open Flow (Runs)
variable {g : Getter} {bare : Bool} {expected : DataViews.Error}
  {h t : Heap Unit} {observer : Calls Unit} {sys : Flow.System (Heap Unit) Invocation Unit}
  {claims : Claims} {text : Values.Text} {target : DataViewBrand.Target}
  {p : DataViewAccess.Program} {strict helper : Bool}


variable {S Q R : Type} {system : Flow.System S Q R} {slots : Slots}
  {load : S → TypedArrays.Observe} {s u : S} {self : V} {result : Except Failure V}

def getter (slots : Slots) (load : S → TypedArrays.Observe) (self : V) (g : Getter) :
    Flow.Plan S Q R (Except Failure V) :=
  match DataViews.read slots self with
  | none => .done (.error .brand)
  | some (i,v) =>
    match g with
    | .buffer => .done (.ok (.object v.buffer))
    | _ => .read fun s =>
      match v.size i (load s v.buffer) with
      | none => .done (.error .bounds)
      | some n => .done (.ok (.primitive (.number (.ofNat (if g = .byteLength then n else v.offset)))))

theorem getter_iff :
    Runs system (getter slots load self g) s result u ↔
      DataViews.get slots (load s) self g = result ∧ s = u := by
  rw [getter,DataViews.get]
  cases DataViews.read slots self with
  | none => exact Flow.Runs.done_iff
  | some pair =>
    obtain ⟨i,v⟩ := pair
    cases g with
    | buffer => exact Flow.Runs.done_iff
    | byteLength | byteOffset =>
      dsimp only
      rw [Flow.Runs.read_iff]
      cases v.size i (load s v.buffer) <;> exact Flow.Runs.done_iff

theorem detached {i : ObjectId} {v : Slot} (hit : DataViews.read slots self = some (i,v))
    (removed : load s v.buffer = .detached) :
    Runs system (getter slots load self .buffer) s (.ok (.object v.buffer)) s ∧
    Runs system (getter slots load self .byteLength) s (.error .bounds) s ∧
    Runs system (getter slots load self .byteOffset) s (.error .bounds) s := by
  obtain ⟨get,short,offset⟩ := getter_detached hit removed
  exact ⟨getter_iff.mpr ⟨get,rfl⟩,getter_iff.mpr ⟨short,rfl⟩,getter_iff.mpr ⟨offset,rfl⟩⟩

theorem brand (missing : DataViews.read slots self = none) :
    Runs system (getter slots load self g) s (.error .brand) s :=
  getter_iff.mpr ⟨getter_missing missing _ _,rfl⟩

abbrev Code (A : Type) := Flow.Plan (Heap Unit) Invocation Unit A
abbrev Reply := Objects.Completion V

def dispatch (g : Getter) : Flow.OrdinaryAccess.Dispatcher Unit Invocation Unit :=
  fun fn self args =>
    if fn = address g ∧ args = [] then
      (getter (DataViewTable.slots DataViewDirect.initialStore)
        (fun _ => DataViewDirect.initialStore.load) self g).bind fun
          | .ok v => .done (.normal v)
          | .error .brand | .error .bounds => .done .typeError
          | .error _ => .done (.throwValue .undef)
    else .done (.throwValue .undef)

theorem dispatches (g : Getter) : Flow.OrdinaryAccess.Dispatches sys (dispatch g) (call g) := by
  intro fn self args h r t
  change Runs sys (dispatch g fn self args) h r t ↔ some (call g fn self args h) = some (r,t)
  rw [dispatch,call]
  split
  · rw [Flow.Runs.bind_iff]
    constructor
    · rintro ⟨x,mid,ran,done⟩
      obtain ⟨eq,rfl⟩ := getter_iff.mp ran
      change invoke g self = x at eq
      rw [eq]
      cases x with
      | ok => cases done;rfl
      | error e => cases e <;> cases done <;> rfl
    · intro eq
      refine ⟨invoke g self,h,getter_iff.mpr ⟨rfl,rfl⟩,?_⟩
      cases got : invoke g self with
      | ok => rw [got] at eq;cases eq;exact .done
      | error e => rw [got] at eq;cases e <;> cases eq <;> exact .done
  · constructor <;> intro eq <;> cases eq
    · rfl
    · exact .done

end JsProof.Test262.DataViewAccessComposition
