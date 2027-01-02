import JModelArrayCoercionScript
import Test262ArraySignedStage

/-!
Install the three Number objects after the borrowed method. For each
boxed input, resolve prototype on the constructor, allocate an object,
then record the Number slot and reset the conversion log.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SignedLengthVM
open Objects Test262
open Test262.ArrayCoercion (Memory initial)
open Test262.ArraySigned (function proto ctor protoKey Method Input Started Supplied Wrapped)
open GeneratorMeta (V num)
open Flow.Linear (Code machine effect)
open Flow (Runs)
open ArrayConversionVM (alloc method enter method_iff object_method)
variable {h t u : Memory} {v : V} {m : Method} {x : Input}

def parent : Object :=
  { prototype := some ArrayCoercion.objectProto,
    properties := [(Conversion.valueOfKey,.data (.object function) true false true)] }

def constructor : Object :=
  {properties := [(protoKey,.data (.object proto) false false false)]}

def install : Code Memory Unit :=
  (alloc {}).bind fun _ =>
  (alloc parent).bind fun _ =>
  (alloc constructor).bind fun _ => .done ()

theorem installed (h : Memory) : effect install h = some ((),ArraySigned.attach h) := by
  change some ((),{h with nodes:=((h.nodes ++ [({} : Object)]) ++ [parent]) ++ [constructor]}) = _
  rw [List.append_assoc,List.append_assoc]
  rfl

def begin (m : Method) : Code Memory Unit :=
  (ArrayConversionVM.enter (.borrowed m)).bind fun _ => install

theorem begin_iff : Runs machine (begin m) initial () h ↔ Started m h := by
  rw [begin,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,u,first,last⟩
    rw [Flow.Linear.runs_iff,installed] at last
    exact ⟨u,ArrayConversionVM.enter_iff.mp first,congrArg Prod.snd (Option.some.inj last)⟩
  · rintro ⟨u,first,rfl⟩
    exact ⟨(),u,ArrayConversionVM.enter_iff.mpr first,Flow.Linear.runs_iff.mpr (installed u)⟩

theorem start_iff : ArraySigned.start m = some h ↔ Runs machine (begin m) initial () h := by
  rw [begin_iff]
  refine ⟨ArraySigned.started,?_⟩
  rintro ⟨u,first,rfl⟩
  rw [ArraySigned.start,ArrayConversionVM.started_iff.mpr (ArrayConversionVM.enter_iff.mpr first)]
  rfl

def box : Code Memory V :=
  (method ctor protoKey proto).bind fun _ =>
  (alloc (Boxing.blank proto)).bind fun i =>
    .read fun t => .write {t with extra := ArraySigned.remember t.extra i (num 0)}
      (.done (.object i))

theorem box_effect (h : Memory) :
    effect box h = (effect (method ctor protoKey proto) h >>= fun r =>
      some (.object r.2.nodes.length,
        {(r.2.allocate (Boxing.blank proto)).2 with
          extra := ArraySigned.remember r.2.extra r.2.nodes.length (num 0)})) := by
  rw [box,Flow.Linear.sequence]
  rfl

theorem box_iff : Runs machine box h v t ↔ Wrapped h v t := by
  rw [Flow.Linear.runs_iff,box_effect]
  constructor
  · intro ok
    obtain ⟨⟨⟨⟩,u⟩,cls,fresh⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨found,rfl⟩ := method_iff.mp (Flow.Linear.runs_iff.mpr cls)
    cases fresh
    exact .make rfl (Iteration.Indexed.get_data found _) rfl
      (h.allocate_fresh (Boxing.blank proto)) (h.node_allocate (Boxing.blank proto)) rfl
      (fun _ _ was => Heap.allocate_preserves was _)
  · intro old
    cases old with
    | make _ read fresh =>
      rw [Flow.Linear.runs_iff.mp (method_iff.mpr (object_method.mp read))]
      cases fresh
      rfl

def supply : Input → Code Memory V
  | .primitive n => .read fun h => .write {h with extra := {}} (.done (.primitive (.number n)))
  | .boxed _ => box

theorem supply_iff : Runs machine (supply x) h v t ↔ Supplied h x v t := by
  cases x with
  | boxed =>
    exact ⟨fun hit => .object (box_iff.mp hit),fun ok => by cases ok with
      | object made => exact box_iff.mpr made⟩
  | primitive =>
    rw [Flow.Linear.runs_iff]
    exact ⟨fun hit => by cases hit; exact .primitive,fun ok => by cases ok; rfl⟩

theorem input_iff : ArraySigned.input h x = some (v,t) ↔ Runs machine (supply x) h v t := by
  rw [supply_iff]
  refine ⟨ArraySigned.supplied,?_⟩
  intro ok
  cases ok with
  | primitive => rfl
  | object made =>
    cases made with
    | make _ read fresh =>
      rw [ArraySigned.input,ArraySigned.wrap,(object_method.mp read).1]
      rw [ArrayConversionVM.guarded (decide_eq_true (Eq.refl _)),fresh]
      rfl

end JsProof.JSCert.Registered.SignedLengthVM
