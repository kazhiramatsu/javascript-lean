import Test262TypedArrayIndexRealmRead

/-! Evaluate the read before detach in the foreign view's live block.
All later property operations use the detached witness. Successful
assignment still requires an actual scalar conversion. Definition
rejects an invalid index before conversion and creates the TypeError
of the invoked Object.defineProperty intrinsic. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayIndexRealm
open Objects TypedArrays
open Values (Datum)
open TypedArrayIndex (Snapshot Prepared Sample Classified)
open TypedArrayWrite (Primitive scalar isBig indexed_iff fromView fromHeap)

def Program.live (p : Program) : Sample := ⟨p.family,false,false,false,p.cells⟩
def Program.off (p : Program) : Sample := ⟨p.family,false,false,true,p.cells⟩
def Program.big (p : Program) : Bool := decide (p.family = .big)

def numeric (key : Key) :=
  match TypedArrayIndex.route key with
  | some (.numeric _) => true
  | _ => false

theorem numeric_iff : numeric key = true ↔ ∃ n, Classified key (.numeric n) := by
  rw [numeric]
  constructor
  · intro ok
    cases entry : TypedArrayIndex.route key with
    | none => rw [entry] at ok;cases ok
    | some kind =>
      rw [entry] at ok
      cases kind with
      | ordinary => cases ok
      | numeric n => exact ⟨n,TypedArrayIndex.classified_iff.mp entry⟩
  · rintro ⟨_,tag⟩;rw [tag.run]

def available (p : Program) (key : Key) :=
  match TypedArrayIndex.route key with
  | some (.numeric n) => (p.live.descriptor n).isSome
  | _ => false

def Captured (a : Snapshot) (key : Key) (d : Descriptor) :=
  ∃ n, Classified key (.numeric n) ∧ a.descriptor n = some d ∧
    ∀ (S : Type) (h : Heap S), TypedArrayIndex.inspect a h key = some (some d)

variable {p : Program} {k : Element} {little : Bool} {mem : DataViews.Bytes} {key : Key}

theorem live (ready : Prepared p.off k .passthrough little mem) :
    Prepared p.live k .passthrough little mem :=
  ⟨ready.allocated,ready.length,ready.initialized,(fun no => by cases no),(fun no => by cases no)⟩

theorem captured_iff (ready : Prepared p.off k .passthrough little mem) :
    available p key = true ↔ ∃ d, Captured (p.live.snapshot k .passthrough little mem) key d := by
  rw [available]
  have image := live ready
  constructor
  · intro ok
    cases entry : TypedArrayIndex.route key with
    | none => rw [entry] at ok;cases ok
    | some kind =>
      rw [entry] at ok
      cases kind with
      | ordinary => cases ok
      | numeric n =>
        have tag := TypedArrayIndex.classified_iff.mp entry
        cases desc : p.live.descriptor n with
        | none => dsimp only at ok;rw [desc] at ok;cases ok
        | some d =>
          have same := (image.matches n).symm.trans desc
          refine ⟨d,n,tag,same,?_⟩
          intro S h
          rw [← same]
          exact TypedArrayIndex.own_iff.mpr (.numeric tag)
  · rintro ⟨d,n,tag,seen,_⟩
    rw [tag.run]
    dsimp only
    rw [image.matches n,seen];rfl

def coerces (big : Bool) (d : Datum) :=
  match scalar big d with
  | some (.normal _) => true
  | _ => false

theorem coerces_iff :
    coerces big d = true ↔ ∃ x, scalar big d = some (.normal x) := by
  rw [coerces]
  constructor
  · intro ok
    cases converted : scalar big d with
    | none => rw [converted] at ok;cases ok
    | some result =>
      rw [converted] at ok
      cases result with
      | typeError | throwValue => cases ok
      | normal => exact ⟨_,rfl⟩
  · rintro ⟨_,cast⟩;rw [cast]

def Stored (a : Snapshot) (key : Key) (v : Datum) :=
  ∀ (S : Type) (h : Heap S) (hook : Primitive S) (call : Calls S),
    TypedArrayWrite.setIndexed hook call (fromView a) (fromHeap a h) key (.primitive v)
      (.object a.record.id) = some (.normal true,fromHeap a h)

theorem stored {a : Snapshot} (off : a.record.capacity = .detached)
    (tag : Classified key (.numeric n))
    (cast : scalar (isBig a.record.view.element) v = some (.normal d)) : Stored a key v := by
  intro S h hook call
  exact indexed_iff.mpr ⟨n,tag,.same rfl (TypedArrayWrite.after_detach (.scalar rfl cast) off n)⟩

def errorOrigin (site : Site) : Objects.Completion Objects.Value → Option Site
  | .typeError => some site
  | _ => none

def Refused (a : Snapshot) (owner expected : Site) (key : Key) (d : Descriptor) :=
  ∀ (S : Type) (h : Heap S) (hook : Primitive S),
    TypedArrayWrite.defineIndexed hook (fromView a) (fromHeap a h) key (.full d) =
      some (.normal false,fromHeap a h) ∧
    errorOrigin owner (TypedArrayWrite.orThrow a.record.id (.normal false)) = some expected

theorem refused {a : Snapshot} (off : a.record.capacity = .detached)
    (tag : Classified key (.numeric n)) (owner : Site) (d : Descriptor) :
    Refused a owner owner key d := by
  intro S h hook
  exact ⟨TypedArrayWrite.define_detached off tag hook _ _,rfl⟩

theorem wrong_origin {a : Snapshot} {owner expected : Site}
    (caught : Refused a owner expected key d) : owner = expected :=
  Option.some.inj (caught Unit ⟨[],()⟩ (fun _ _ => none)).2

end JsProof.Test262.TypedArrayIndexRealm
