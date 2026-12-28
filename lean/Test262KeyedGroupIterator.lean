import Test262KeyedGroupRealm

/-!
The default array iterator checks the current length and item.
The string iterator advances by one code point, preserving lone
surrogates. Only the admitted custom factory exposes a return method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedGroup
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Groups (Mode)
open ObjectBox (World)
open Keyed.Groups (Request Group Rows Origin End)

def begin (src : Source) (h : Memory) (self : V) : Response :=
  if self ≠ h.extra.input then bad h else
  match src with
  | .array _ =>
    let (i,t) := h.allocate (Boxing.blank iteratorProto)
    (.normal (.object i),{t with extra := {t.extra with iterator := some i}})
  | .string s =>
    let (i,t) := h.allocate (Boxing.blank iteratorProto)
    (.normal (.object i),{t with extra := {t.extra with iterator := some i,rest := .ready s}})
  | .nextThrows =>
    match self with
    | .object i => (.normal self,{h with extra := {h.extra with iterator := some i}})
    | _ => bad h
  | .endless _ =>
    let o := KeyedTable.object.put Keyed.Constructor.nextKey (.fresh (.object nextFn))
    let (i,t) := h.allocate (o.put Assignment.Closing.returnKey (.fresh (.object returnFn)))
    (.normal (.object i),{t with extra := {t.extra with iterator := some i}})
  | .missing _ => bad h

def current (h : Memory) (n : Nat) : Option (Option V) := do
  let .object i := h.extra.input | none
  KeyedTable.verifyRead (project h) i Assign.lengthKey (num n)
  if h.extra.index < n then
    return some (← ObjectBox.read (project h) i (Assign.indexKey h.extra.index))
  return none

def emit (h : Memory) (item : Option V) : Response :=
  let (i,t) := h.allocate (KeyedAdder.result item)
  let index := if item.isSome then h.extra.index+1 else h.extra.index
  (.normal (.object i),{t with extra := {t.extra with index := index}})

def advance (src : Source) (h : Memory) : Response :=
  let h := {h with extra := {h.extra with pulls := h.extra.pulls+1}}
  match src with
  | .array xs =>
    match current h xs.length with
    | some item => emit h item
    | none => bad h
  | .string _ =>
    let r := Strings.Iteration.resume h.extra.rest
    let u := {h with extra := {h.extra with rest := r.after}}
    emit u (r.value.map fun s => .primitive (.text s))
  | .endless d => emit h (some (.primitive d))
  | .nextThrows => raise h
  | .missing _ => bad h

def sameIterator (h : Memory) (self : V) := h.extra.iterator.map Value.object == some self

def close (h : Memory) (self : V) : Response :=
  if sameIterator h self then
    let (i,t) := h.allocate KeyedTable.object
    (.normal (.object i),{t with extra := {t.extra with closes := t.extra.closes+1}})
  else bad h

def iteratorCall (src : Source) (h : Memory) (fn : ObjectId) (self : V) : Response :=
  if fn = valuesFn then begin src h self else
  if fn = nextFn ∧ sameIterator h self then advance src h else
  if fn = returnFn then close h self else bad h

theorem close_count {h : Memory} {it : ObjectId} (ok : h.extra.iterator = some it) :
    (close h (.object it)).2.extra.closes = h.extra.closes + 1 := by
  have eq : sameIterator h (.object it) = true := by
    rw [sameIterator,ok]
    exact beq_self_eq_true _
  rw [close,ite_eq_left eq];rfl

theorem string_next (h : Memory) (s : Text) :
    Strings.Iteration.Advances h.extra.rest (Strings.Iteration.resume h.extra.rest) ∧
    (advance (.string s) h).2.extra.rest = (Strings.Iteration.resume h.extra.rest).after :=
  ⟨Strings.Iteration.advances _,rfl⟩

theorem array_next {h : Memory} {n : Nat} {item : V}
    (ok : current h n = some (some item)) :
    ∃ i, h.extra.input = .object i ∧ h.extra.index < n ∧
      ClassBoxed.Data (project h) i Assign.lengthKey (num n) ∧
      ClassBoxed.Data (project h) i (Assign.indexKey h.extra.index) item := by
  unfold current at ok
  cases source : h.extra.input <;> rw [source] at ok <;> try cases ok
  obtain ⟨⟨⟩,length,rest⟩ := unpack ok
  by_cases inside : h.extra.index < n
  · rw [ite_eq_left inside] at rest
    obtain ⟨_,found,done⟩ := unpack rest
    cases done
    exact ⟨_,rfl,inside,KeyedTable.verify_iff.mp length,ClassBoxed.data_iff.mp found⟩
  · rw [ite_eq_right inside] at rest;cases rest
end JsProof.Test262.KeyedGroup
