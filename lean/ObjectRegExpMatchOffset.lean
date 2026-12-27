import ObjectSpeciesConstructor
import ObjectRegExpNext
import ObjectRegExpFlagsAccess

/-! ECMA-262 (2025) §§22.2.6.9 and 22.2.9.1. The matcher already
exists when the original lastIndex is read. A strict write precedes
generator creation. Only the observed flags string supplies global and
fullUnicode, even when a foreign species produced the matcher. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpMatchAll
open Values (Text Number)
open ArraySearch (truncate toLength limit)
open Outcome (after Follows)
open RegExpExec (lastKey)

structure Matcher where
  id : ObjectId
  pattern : Option Text
  flags : Option Text

structure Ops (S : Type) where
  species : SpeciesConstructor.Ops S
  strings : Strings.Ops S
  flagsGetter : ObjectId
  setter : Calls S
  iteratorPrototype : ObjectId
  construct : Heap S → ObjectId → ObjectId → Text → Option (Outcome S Matcher)

structure Result where
  id : ObjectId
  matcher : Matcher
  source : Text
  observed : Text
  offset : Nat

def Result.request (r : Result) : RegExpExec.Request :=
  ⟨r.matcher.id,r.source,r.observed.contains 103,
   r.observed.contains 117 || r.observed.contains 118⟩

variable {S : Type}

def generator (ops : Ops S) : Object := {prototype := some ops.iteratorPrototype}

def create (ops : Ops S) (s flags : Text) (m : Matcher) (k : Nat)
    (h : Heap S) : Outcome S Result :=
  let (j,t) := h.allocate (generator ops)
  (.normal ⟨j,m,s,flags,k⟩,t)

theorem captured (ops : Ops S) (s flags : Text) (m : Matcher) (k : Nat) (h : Heap S) :
    ∃ r t, create ops s flags m k h = (.normal r,t) ∧ h.node r.id = none ∧
      t.node r.id = some (generator ops) ∧
      (∀ i o, h.node i = some o → t.node i = some o) ∧
      r.request.receiver = m.id ∧ r.request.subject = s ∧
      r.request.global = flags.contains 103 ∧
      r.request.unicode = (flags.contains 117 || flags.contains 118) ∧ r.offset = k :=
  ⟨_,_,rfl,h.allocate_fresh (generator ops),h.node_allocate (generator ops),
    fun _ _ ok => Heap.allocate_preserves ok (generator ops),rfl,rfl,rfl,rfl,rfl⟩

def offset (n : Number) := toLength (truncate n)

theorem offset_exact (n : Number) :
    offset n ≤ limit ∧ truncate (.ofNat (offset n)) = .natural (offset n) :=
  ⟨ArraySearch.length_bounded _,ArraySearch.trunc_nat
    (Nat.le_trans (ArraySearch.length_bounded _) (by decide))⟩

def store (ops : Ops S) (s flags : Text) (m : Matcher) (n : Number) (h : Heap S) :=
  after (Objects.set ops.setter h m.id lastKey (.primitive (.number (.ofNat (offset n))))
    (.object m.id) ops.species.fuel) fun yes t =>
    some (if yes then create ops s flags m (offset n) t else (.typeError,t))

def Stored (ops : Ops S) (s flags : Text) (m : Matcher) (n : Number) (h : Heap S) :=
  Follows (Objects.Set ops.setter h m.id lastKey (.primitive (.number (.ofNat (offset n))))
    (.object m.id) ops.species.fuel) fun yes t out =>
    (if yes then create ops s flags m (offset n) t else (.typeError,t)) = out

variable {ops : Ops S} {s flags : Text} {m : Matcher} {h : Heap S} {n : Number}

theorem store_iff : store ops s flags m n h = some out ↔ Stored ops s flags m n h out :=
  Outcome.after_iff (fun _ => set_iff.symm) (fun _ _ => ⟨Option.some.inj,congrArg some⟩)

theorem rejected (no : Objects.Set ops.setter h m.id lastKey
    (.primitive (.number (.ofNat (offset n)))) (.object m.id) ops.species.fuel (.normal false,t))
    (s flags : Text) : Stored ops s flags m n h (.typeError,t) := .normal no rfl

def finish (ops : Ops S) (i : ObjectId) (s flags : Text) (m : Matcher) (h : Heap S) :=
  after (get ops.species.getter h i lastKey (.object i) ops.species.fuel) fun v t =>
    after (Strings.toNumber ops.strings t v) (store ops s flags m)

def Finished (ops : Ops S) (i : ObjectId) (s flags : Text) (m : Matcher) (h : Heap S) :=
  Follows (Get ops.species.getter h i lastKey (.object i) ops.species.fuel) fun v t =>
    Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
      (Stored ops s flags m)

theorem finish_iff :
    finish ops i s flags m h = some out ↔ Finished ops i s flags m h out :=
  Outcome.after_iff (fun _ => get_iff.symm) fun _ _ =>
    Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => store_iff

end JsProof.Objects.RegExpMatchAll
