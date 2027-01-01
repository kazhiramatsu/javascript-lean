import FlowTypedCtorNewImage
import FlowTypedArrayConcreteGetter

/-! The length and optional backing buffer come from inherited getters
with the typed instance as receiver. Element observations consume the
actual byte image before constructor and prototype comparisons. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNewComposition
open TypedCtorNew
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open Values (Datum)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open DataViewFlow (Trace)
open Flow (Runs)
open TypedArrayFactoryComposition (followed required)
variable {x : Source} {e src : Element} {le : Bool} {f : Factory}
  {cs : Column} {mem : Bytes} {post : TypedCtorNew.Post} {a : Actual} {b : Buffer} {n : Nat}
open TypedArrayStates (targetId target bufferId Layout)
open TypedArrayFamily (address projection)
open TypedArrayBrands (number)
open TypedArrayInstances (Getter)
variable {l : Layout} {g : Getter} {v w : Objects.Value}

def inherited (l : Layout) (n : Nat) (g : Getter) (value : Objects.Value) : Code Unit Unit :=
  let h := projection l.kind .prototype g.key
  let fire := TypedArrayConcreteComposition.perform (l.store (.live n)) TypedCtorProto.calls
  let field := TypedArrayProperties.propertyKey g.key
  executeAt (Flow.OrdinaryAccess.get fire (address .prototype l.kind) field target 2)
    h (.normal value) h

theorem inherited_iff (known : Access l n g w) :
    Trace (inherited l n g v) () () () ↔ Access l n g v := by
  rw [inherited]
  dsimp only
  rw [executeAt_iff,Trace,Flow.VM.execution_iff,
    Flow.OrdinaryAccess.get_iff (TypedArrayConcreteComposition.dispatch _ TypedCtorProto.calls)]
  constructor
  · intro actual
    have expected := Objects.get_iff.mp (known TypedCtorProto.calls)
    cases Option.some.inj (expected.symm.trans actual)
    exact known
  · exact fun ok => Objects.get_iff.mp (ok TypedCtorProto.calls)

def contents (a : Snapshot) (xs : Column) : Code Unit Unit :=
  require (a.record.length = some xs.length) <|
    indexed (fun i v => expect (a.value i = .primitive v)) 0 xs

theorem contents_iff {a : Snapshot} :
    Trace (contents a cs) () () () ↔ Contents a cs := by
  rw [contents,required,indexed_iff]
  constructor
  · rintro ⟨size,items⟩
    refine ⟨size,?_⟩
    intro i v hit
    have found := expect_iff.mp (items i v hit)
    rw [Nat.zero_add] at found
    exact found
  · rintro ⟨size,items⟩
    refine ⟨size,?_⟩
    intro i v hit
    rw [Nat.zero_add]
    exact expect_iff.mpr (items i v hit)

def optional (a : Snapshot) : Option Column → Code Unit Unit
  | none => .done ()
  | some xs => contents a xs

theorem optional_iff {a : Snapshot} {cols : Option Column} :
    Trace (optional a cols) () () () ↔ ∀ xs, cols = some xs → Contents a xs := by
  cases cols with
  | none => exact ⟨fun _ _ h => (by cases h),fun _ => .refl⟩
  | some xs =>
    rw [optional,contents_iff]
    exact ⟨fun ok _ eq => Option.some.inj eq ▸ ok,fun all => all _ rfl⟩

def backing (x : Source) (l : Layout) (n : Nat) (check : Bool) : Code Unit Unit :=
  if check then require (x.aliases = true) (inherited l n .buffer (.object bufferId))
  else .done ()

theorem backing_iff {check : Bool} :
    Trace (backing x l n check) () () () ↔
      (check = true → x.aliases = true ∧ Access l n .buffer (.object bufferId)) := by
  cases check with
  | false => exact ⟨fun _ bad => (by cases bad),fun _ => .refl⟩
  | true =>
    rw [backing,ite_eq_left rfl,required,inherited_iff (lengths l n).2]
    exact ⟨fun h _ => h,fun h => h rfl⟩

def observe (x : Source) (e : Element) (f : Factory) (le : Bool) (mem : Bytes) :
    TypedCtorNew.Post → Code Unit Unit
  | .extensible => extensible (view e) targetId true
  | .items xs => contents ((x.sample e).snapshot e f le mem) xs
  | .shape n aliases cols =>
    let q := (x.sample e).request
    let a := (x.sample e).snapshot e f le mem
    (inherited (q.layout e f) (q.capacity e) .length (number n)).bind fun _ =>
    (backing x (q.layout e f) (q.capacity e) aliases).bind fun _ =>
    (optional a cols).bind fun _ => inspect e a

theorem observe_iff :
    Trace (observe x e f le mem post) () () () ↔ Holds x e f le mem post := by
  cases post with
  | extensible => exact expect_iff
  | items => exact contents_iff
  | shape n aliases cols =>
    rw [observe]
    dsimp only
    rw [followed,inherited_iff (lengths _ _).1,followed,backing_iff,followed,optional_iff,
      inspect_iff rfl]
    exact ⟨fun ⟨len,buf,items,read⟩ => ⟨len,read,buf,items⟩,
      fun ⟨len,read,buf,items⟩ => ⟨len,buf,items,read⟩⟩

theorem copy_contents {image : Bytes} (same : TypedFill.Same image mem)
    (ok : Contents ((x.sample e).snapshot e f le mem) cs) :
    Contents ((x.sample e).snapshot e f le image) cs :=
  ⟨ok.1,fun i v hit => (TypedFill.same_value same _ _ _).trans (ok.2 i v hit)⟩

theorem holds_image {image : Bytes} (same : TypedFill.Same image mem)
    (ok : Holds x e f le mem post) : Holds x e f le image post := by
  cases post with
  | extensible => exact ok
  | items => exact copy_contents same ok
  | shape => exact ⟨ok.1,projected _ _ rfl,ok.2.2.1,fun _ eq => copy_contents same (ok.2.2.2 _ eq)⟩

def allocate (x : Source) (e : Element) (f : Factory) (le : Bool) (post : TypedCtorNew.Post) : Code Unit Unit :=
  (build x e f le).bind fun mem => observe x e f le mem post

theorem allocate_iff :
    Trace (allocate x e f le post) () () () ↔
      ∃ mem, Made x e f le mem ∧ Holds x e f le mem post := by
  rw [allocate,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨mem,⟨⟩,start,endOfRun⟩
    exact ⟨mem,built (Flow.VM.execution_iff.mpr start),observe_iff.mp
      (Flow.VM.execution_iff.mpr endOfRun)⟩
  · rintro ⟨_,ready,ok⟩
    obtain ⟨image,ran,same⟩ := realize ready
    exact ⟨image,(),Flow.VM.execution_iff.mp ran,
      Flow.VM.execution_iff.mp (observe_iff.mpr (holds_image same ok))⟩

end JsProof.Test262.TypedCtorNewComposition
