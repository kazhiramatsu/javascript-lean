import FlowClassOrdinaryGet

/-! OrdinarySetWithOwnDescriptor. An inherited writable property may
    define data on the receiver. A setter's normal return is ignored,
    but any thrown completion and its heap are preserved. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.OrdinaryAccess
open Objects (Heap Object ObjectId Key Descriptor Found Value Calls Outcome Completion)
open Effect (Implements)
open ObjectEffect (Code)

variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {fire : Dispatcher S Q R} {call : Calls S}

def data (key : Key) (value : Objects.Value) : Objects.Value → Code S Q R Bool
  | .object id => .read fun h =>
    match h.node id with
    | none => .blocked "missing receiver"
    | some obj =>
      match obj.replacement key value with
      | none => .done (.normal false)
      | some d => .write (h.setNode id (obj.put key d)) (.done (.normal true))
  | _ => .done (.normal false)

theorem data_iff (key value receiver) :
    Implements sys (data key value receiver)
      (fun h => Objects.writeData h key value receiver) := by
  cases receiver with
  | object id =>
    intro h out t
    dsimp only [data,Objects.writeData]
    rw [Runs.read_iff]
    cases h.node id with
    | none => exact Implements.blocked _
    | some obj =>
      dsimp only
      cases obj.replacement key value with
      | none => exact Implements.done _
      | some =>
        dsimp only
        rw [Runs.write_iff,Runs.done_iff,Option.some.injEq,Prod.mk.injEq]
  | _ => exact Implements.done _

def write (fire : Dispatcher S Q R) (key : Key) (value receiver : Objects.Value) :
    Option Descriptor → Code S Q R Bool
  | none | some (.data _ true ..) => data key value receiver
  | some (.data _ false ..) | some (.accessor _ none ..) => .done (.normal false)
  | some (.accessor _ (some id) ..) =>
    ObjectEffect.next (fire id receiver [value]) fun _ => .done (.normal true)

theorem write_iff (ok : Dispatches sys fire call) (key value receiver d) :
    Implements sys (write fire key value receiver d)
      (fun h => Objects.writeDescriptor call h key value receiver d) := by
  cases d with
  | none => exact data_iff ..
  | some desc =>
    cases desc with
    | data _ writable =>
      cases writable with
      | false => exact Implements.done _
      | true => exact data_iff ..
    | accessor _ setter =>
      cases setter with
      | none => exact Implements.done _
      | some id =>
        have done : Implements sys
            (ObjectEffect.next (fire id receiver [value]) (fun _ => .done (.normal true)))
            (fun h => Objects.Compound.chain (some (call id receiver [value] h))
              (fun _ t => some (.normal true,t))) :=
          ObjectEffect.chain (ok ..) (fun _ => Implements.done _)
        intro h out t
        dsimp only [write,Objects.writeDescriptor]
        rw [done]
        dsimp only
        rcases call id receiver [value] h with ⟨_|_|_,_⟩ <;> rfl

def set (fire : Dispatcher S Q R) (base : ObjectId) (key : Key)
    (value receiver : Objects.Value) (fuel : Nat) : Code S Q R Bool :=
  (lookup base key fuel).bind fun hit => write fire key value receiver (hit.map Found.descriptor)

theorem set_iff (ok : Dispatches sys fire call) (base key value receiver fuel) :
    Implements sys (set fire base key value receiver fuel)
      (fun h => Objects.set call h base key value receiver fuel) :=
  after_lookup (k := write fire key value receiver)
    (f := fun d h => Objects.writeDescriptor call h key value receiver d) base key fuel
    (write_iff ok key value receiver)

def strict (fire : Dispatcher S Q R) (base : ObjectId) (key : Key)
    (value receiver : Objects.Value) (fuel : Nat) : Code S Q R Objects.Value :=
  ObjectEffect.next (set fire base key value receiver fuel) fun success =>
    .done (if success then .normal value else .typeError)

theorem strict_iff (ok : Dispatches sys fire call) (base key value receiver fuel) :
    Implements sys (strict fire base key value receiver fuel)
      (fun h => Objects.strictSet call h base key value receiver fuel) := by
  have run : Implements sys (strict fire base key value receiver fuel)
      (fun h => Objects.Compound.chain (Objects.set call h base key value receiver fuel)
        (fun success t => some ((if success then .normal value else .typeError),t))) :=
    ObjectEffect.chain (set_iff ok ..) (fun _ => Implements.done _)
  intro h out t
  rw [run]
  dsimp only [Objects.strictSet]
  cases Objects.set call h base key value receiver fuel with
  | none => rfl
  | some result =>
    rcases result with ⟨⟨_|_⟩|_|_,_⟩ <;> rfl

theorem writes_setter {h t : Heap S} {base key value receiver fuel owner fn getter e c out}
    (found : Objects.search h base key fuel =
      some (some ⟨owner,.accessor getter (some fn) e c⟩)) :
    Runs sys (set fire base key value receiver fuel) h out t ↔
      Runs sys (ObjectEffect.next (fire fn receiver [value])
        (fun _ => .done (.normal true))) h out t := by
  rw [set,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,last⟩
    obtain ⟨hit,rfl⟩ := unchanged.mp first
    cases Option.some.inj (found.symm.trans hit)
    exact last
  · exact fun ran => ⟨_,_,unchanged.mpr ⟨found,rfl⟩,ran⟩

theorem strict_setter {h t : Heap S} {base key value receiver fuel owner fn getter e c out}
    (found : Objects.search h base key fuel =
      some (some ⟨owner,.accessor getter (some fn) e c⟩))
    (ran : Runs sys (fire fn receiver [value]) h out t) :
    Runs sys (strict fire base key value receiver fuel) h (out.map fun _ => value) t := by
  have done : Runs sys (set fire base key value receiver fuel) h (out.map fun _ => true) t := by
    apply (writes_setter found).mpr
    refine Runs.bind_iff.mpr ⟨_,_,ran,?_⟩
    cases out <;> exact .done
  refine Runs.bind_iff.mpr ⟨_,_,done,?_⟩
  cases out <;> exact .done

end JsProof.Flow.OrdinaryAccess
