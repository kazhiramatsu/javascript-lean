import Test262ArrayFlatLikeRealm

/-!
A caller-provided length getter writes its flag before returning the length.
The second read throws. The callback allocates a fresh pair per present
index. The gap schedule supplies a proof of the complete root traversal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatLike
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reads Reply)
open ArrayFlatSpecies.Read (arrayTerm)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment)

def Width.descriptor : Width → Descriptor
  | .known n => .fresh (num n)
  | .missing => .fresh .undef
  | .once .. => .accessor (some sizeGetter) none true true

def Record.receiver (r : Record) : Object :=
  let start := plain.put lengthKey r.width.descriptor
  let items := r.entries.foldl
    (fun o x => o.put (indexKey x.1) (.fresh (.primitive (.number x.2)))) start
  match r.poison with
  | none => items
  | some (i,_) => items.put (indexKey i) (.accessor (some ArrayFlatLike.poison) none true true)

def Width.get (h : Memory) : Width → Option Reply
  | .once n msg => do
    let .primitive (.flag seen) ← ArrayFlat.readVar h "called" | none
    if seen then return (.throwValue (.primitive (.text msg)),h)
    return (.normal (num n),← ArrayFlat.writeVar h false "called" (flag true))
  | _ => none

theorem first_get {h n msg}
    (start : ArrayFlat.readVar h "called" = some (flag false)) :
    Width.get h (.once n msg) =
      (ArrayFlat.writeVar h false "called" (flag true)).map
        (fun t => (.normal (num n),t)) := by
  rw [Width.get,start]
  cases eq : ArrayFlat.writeVar h false "called" (flag true) <;> rfl

theorem repeated_get {h n msg}
    (seen : ArrayFlat.readVar h "called" = some (flag true)) :
    Width.get h (.once n msg) = some (.throwValue (.primitive (.text msg)),h) := by
  rw [Width.get,seen]
  rfl

def Record.calls (r : Record) (src : Nat) : Calls State := fun f self args h =>
  if self = .object src ∧ args = [] then
    if f = sizeGetter then (r.width.get h).getD (ArrayCopy.unknown h)
    else if f = ArrayFlatLike.poison then
      match r.poison with
      | none => ArrayCopy.unknown h
      | some (_,msg) => (.throwValue (.primitive (.text msg)),h)
    else IteratorCells.invoke f self args h
  else IteratorCells.invoke f self args h

def Mapper.apply (m : Mapper) (h : Memory) (arg : ArrayCallback.Invocation) : Option Reply := do
  guard (decide (arg.callback = .object mapper))
  let [.primitive (.number x),_,.object _] := arg.args | none
  let y ← product x (.ofNat m.scale)
  let (v,t) ← ArrayFlat.build h [num m.constant,.primitive (.number y)]
  return (.normal v,t)

theorem mapped_pair {m : Mapper} {h t x i j v}
    (ok : m.apply h ⟨.object mapper,.undef,[.primitive (.number x),num j,.object i]⟩ =
      some (.normal v,t)) :
    ∃ y, product x (.ofNat m.scale) = some y ∧
      ArrayFlat.build h [num m.constant,.primitive (.number y)] = some (v,t) := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨y,mul,ok⟩ := unpack ok
  obtain ⟨⟨_,_⟩,built,eq⟩ := unpack ok
  cases eq
  exact ⟨y,mul,built⟩

def Record.ops (r : Record) (m : Mapper) (src : Nat) :=
  engine (ArraySearch.ordinary (r.calls src) ArrayBorrow.box ArrayFlat.convert) m.apply

theorem ordinary (r : Record) (m : Mapper) (i : Nat) :
    ArraySearch.Gap.Plain (r.ops m i).callback.base :=
  ⟨r.calls i,ArrayBorrow.box,ArrayFlat.convert,rfl⟩

def Attempt.before (a : Attempt) (h : Memory) :=
  match a.declaration with
  | none => some h
  | some b => ArrayFlat.writeVar h true "called" (flag b)

def Attempt.run (m : Mapper) (h : Memory) (a : Attempt) : Option Memory := do
  let t ← a.before h
  let (i,u) := t.allocate a.item.receiver
  let g ← enter u
  let (.normal (.object j),z) ← Objects.ArrayFlat.Gap.run (a.item.ops m i)
    Arrays.maxLength 1 g (request i) | none
  guard (decide (z.extra.bad = false))
  observe z j a.want

def Attempt.Completed (m : Mapper) (h : Memory) (a : Attempt) (z : Memory) :=
  ∃ t i u g j w, a.before h = some t ∧ t.allocate a.item.receiver = (i,u) ∧
    Entered u g ∧ Objects.ArrayFlat.Executes (a.item.ops m i) Arrays.maxLength 1 g
      (request i) (.normal (.object j),w) ∧ w.extra.bad = false ∧ Observed w j a.want z

theorem completed {a m h z} (ok : Attempt.run m h a = some z) :
    a.Completed m h z := by
  obtain ⟨t,start,ok⟩ := unpack ok
  obtain ⟨g,enter,ok⟩ := unpack ok
  obtain ⟨⟨status,w⟩,hit,ok⟩ := unpack ok
  cases status with
  | normal v =>
    cases v with
    | object j =>
      obtain ⟨_,good,ok⟩ := unpack ok
      exact ⟨t,_,_,g,j,w,start,rfl,entered enter,
        Objects.ArrayFlat.Gap.sound (ordinary _ _ _) hit,
        of_decide_eq_true (guarded good),observed ok⟩
    | _ => cases ok
  | _ => cases ok
end JsProof.Test262.ArrayFlatLike
