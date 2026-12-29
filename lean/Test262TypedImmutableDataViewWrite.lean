import Test262TypedImmutableDataViewReadPair

/-!
The protected setter exits before either conversion and the native TypeError passes constructor identity. A separate mutable control reaches preparation with the converted payload. The control is outside the source script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedImmutableDataView
open JsProof.Values JsProof.Objects
open JsProof.Objects.DataViews (Operation Slot Slots Format Access Conversions Prepares)


abbrev After := Access → Memory → Except DataViews.Error Objects.Value × Memory

def select (f : Format) (id : ObjectId) :=
  Reads (cleared f) id (methodKey f true) (.object setFn)

theorem setter (f : Format) (site : Site) : select f site.view := by
  intro c
  apply get_iff.mpr
  cases site <;> cases f <;> rfl

def blocked (f : Format) (c : Conversions Memory) :=
  Gate.enter (slots true) (fun _ => locked true) Site.frozen.receiver ⟨true,f⟩ c (cleared f)

theorem denied (f : Format) (c : Conversions Memory) (after : After) :
    blocked f c = (.error .immutable,cleared f) ∧
    Gate.run after (blocked f c) = (.error .typeError,cleared f) := by
  have hit : DataViews.read (slots true) Site.frozen.receiver =
      some (Site.frozen.view,Site.frozen.slot) := rfl
  exact ⟨Gate.refusal hit rfl rfl c,Gate.no_write hit rfl rfl c after⟩

/-- Reserve the realm's TypeError constructor and prototype and allocate
the native exception. Their addresses follow both call arrays. -/
def constructorKey := Key.string (Assignments.ascii "constructor")
def errorPrototype := ({} : Object).put constructorKey (.data (.object 15) true false true)
def errorRealm (h : Memory) := ((h.allocate {}).2.allocate errorPrototype).2
def raised (h : Memory) := (errorRealm h).allocate {prototype := some 16}

structure Caught (f : Format) : Prop where
  fresh : (errorRealm (cleared f)).node (raised (cleared f)).1 = none
  classId : Reads (raised (cleared f)).2 (raised (cleared f)).1 constructorKey (.object 15)
  unchanged : (raised (cleared f)).2.extra = (cleared f).extra
  calls : Empty (raised (cleared f)).2
  preserved : (raised (cleared f)).2.node 7 = some twice

theorem caught (f : Format) : Caught f :=
  ⟨Heap.allocate_fresh _ _,fun _ => get_iff.mpr rfl,rfl,⟨rfl,fun _ => get_iff.mpr rfl⟩,rfl⟩

def allowed (f : Format) : Access :=
  ⟨⟨true,f⟩,Site.control.buffer,0,false,some (one f.big)⟩

def companionInput (f : Format) := input true (companion f) (afterValue f)

theorem writable (f : Format) : Gate.Enters (slots true) (fun _ => locked true)
    Site.control.receiver ⟨true,f⟩ (companionInput f) (cleared f) (.ok (allowed f),afterValue f) := by
  apply Gate.enter_iff.mp
  have done : Prepares (slots true) Site.control.receiver ⟨true,f⟩ (companionInput f)
      (cleared f) (.ok (allowed f),afterValue f) :=
    .ready (i:=0) (t:=companion f) (x:=some (one f.big)) (slot_at .control) rfl rfl
      (address .control f true)
  have hit : DataViews.read (slots true) Site.control.receiver =
      some (Site.control.view,Site.control.slot) := slot_at .control
  rw [Gate.enter,hit,DataViews.prepares_iff.mpr done]
  rfl

structure Writable (f : Format) : Prop where
  selected : select f Site.control.view
  index : Actual (cleared f) (companion f)
  numberIndex : DataViews.toIndex .posZero = .ok 0
  primitive : Returned f
  asBig : f.big = true → BigIntConversion.Converted (.primitive (.text [49])) (.value 1)
  asNumber : f.big = false → ops.codec.asNumber (.primitive (.text [49])) =
    some (.normal (.ofNat 1))
  converted : Gate.Enters (slots true) (fun _ => locked true)
    Site.control.receiver ⟨true,f⟩ (companionInput f) (cleared f) (.ok (allowed f),afterValue f)
  indexFirst : Reads (afterValue f) 14 (Assign.indexKey 0) (label offsetLabel)
  valueSecond : Reads (afterValue f) 14 (Assign.indexKey 1) (label valueLabel)
  count : Reads (afterValue f) 14 Assign.lengthKey (.primitive (.number (.ofNat 2)))

theorem contrast (f : Format) : Writable f :=
  ⟨setter f .control,reset_offset f,zero_index,reset_value f,fun _ => one_bigint,
    fun _ => one_number,writable f,(mutable_log f).1,(mutable_log f).2.1,(mutable_log f).2.2⟩

end JsProof.Test262.TypedImmutableDataView
