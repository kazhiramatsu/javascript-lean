import FlowBufferMetaBorrow

/-!
The ordinary and strict scripts execute the same instructions. A name
check returns true after the helper's deletion. A borrowed call completes
with undefined and retains both allocated objects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferMetaComposition
open Objects BufferMeta Flow.Linear
open GeneratorMeta (World V key flag Store)
open DataViewFlow (Trace)
variable {p : BufferMeta.Program} {h t : World} {i f : ObjectId} {q : Expected}
    {r : BufferMeta.Result} {strict helper : Bool}


def entry (p : BufferMeta.Program) := initial p.helper

def scriptPlan : BufferMeta.Program → Code World V
  | .borrow =>
    (GeneratorMetaComposition.fresh .plain {prototype := some GeneratorMeta.objectProto}).bind
      fun receiver => accessor.bind fun f =>
        (dispatch f (.object receiver)).bind fun result =>
          insist (Properties.same result (.object receiver)) (.done .undef)
  | .getterName q => accessor.bind fun f =>
      (inspect f q).bind fun _ => .done (flag true)
  | .ctorName literal q =>
    (read ctor (key "name") 1).bind fun
      | .normal v => insist (Properties.same v (.primitive (.text literal))) <|
          (inspect ctor q).bind fun _ => .done (flag true)
      | _ => .blocked "constructor name was not obtained"

theorem inspect_eq (q : Expected) (i : ObjectId) (h : World) :
    store (inspect i q) h = BufferMeta.inspect h i q := by
  have exactLast (t : World) : store (inspect i q) h = some t ↔
      BufferMeta.inspect h i q = some t :=
    store_trace.symm.trans (inspection_iff.trans inspect_iff.symm)
  cases seen : store (inspect i q) h with
  | some t => exact ((exactLast t).mp seen).symm
  | none =>
    cases a : BufferMeta.inspect h i q with
    | none => rfl
    | some t => cases seen.symm.trans ((exactLast t).mpr a)

def finish (value : V × World) : BufferMeta.Result := ⟨value.1,value.2⟩

theorem script_eq (p : BufferMeta.Program) (strict : Bool) :
    (effect (scriptPlan p) (entry p)).map finish = BufferMeta.run strict p := by
  cases p with
  | borrow =>
    rw [scriptPlan,sequence,GeneratorMetaComposition.fresh_eq]
    change (effect (accessor.bind fun f =>
        (dispatch f (.object withReceiver.1)).bind fun result =>
          insist (Properties.same result (.object withReceiver.1)) (.done .undef))
      withReceiver.2).map finish = _
    rw [sequence,accessor_eq,BufferMeta.run]
    cases BufferMeta.accessor withReceiver.2 with
    | none => rfl
    | some pair =>
      obtain ⟨f,z⟩ := pair
      dsimp only [Bind.bind,Option.bind]
      rw [sequence,dispatch_eq]
      cases BufferMeta.dispatch z f (.object withReceiver.1) with
      | none => rfl
      | some pair =>
        obtain ⟨v,t⟩ := pair
        dsimp only [Bind.bind,Option.bind]
        cases Properties.same v (.object withReceiver.1) <;> rfl
  | getterName q =>
    rw [scriptPlan,sequence,accessor_eq,BufferMeta.run]
    rw [show entry (.getterName q) = initial true by rfl]
    cases BufferMeta.accessor (initial true) with
    | none => rfl
    | some pair =>
      obtain ⟨f,z⟩ := pair
      dsimp only [Bind.bind,Option.bind]
      rw [resume,inspect_eq]
      cases BufferMeta.inspect z f q <;> rfl
  | ctorName x q =>
    rw [scriptPlan,sequence,read_eq,BufferMeta.run]
    rw [show entry (.ctorName x q) = initial true by rfl]
    cases Objects.get invoke (initial true).heap ctor (key "name") (.object ctor) 1 with
    | none => rfl
    | some pair =>
      obtain ⟨c,z⟩ := pair
      cases c with
      | normal value =>
        dsimp only [Option.map,Bind.bind,Option.bind]
        cases Properties.same value (.primitive (.text x)) with
        | false => rfl
        | true =>
          rw [insist,ite_eq_left rfl,resume,inspect_eq]
          cases BufferMeta.inspect {initial true with heap := z} ctor q <;> rfl
      | _ => rfl

def File (p : BufferMeta.Program) (r : BufferMeta.Result) :=
  Trace (scriptPlan p) (entry p) r.value r.last

theorem file_iff (strict : Bool) : File p r ↔ Runs strict p r := by
  rw [File,Trace,trace_iff,← run_iff,← script_eq p strict]
  cases effect (scriptPlan p) (entry p) with
  | none => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad⟩
  | some pair =>
    obtain ⟨v,t⟩ := pair
    cases r
    constructor <;> intro h <;> cases h <;> rfl

end JsProof.Test262.BufferMetaComposition
