import Test262IteratorZipRealm

/-!
A dispatch table for synchronous array iteration, literal methods,
length counters and re-entrant requests. Nonempty arguments, the wrong
receiver and unmodeled operations invalidate the entire observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZip
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open Iteration
open Iteration.Helper (Request)
open Keyed.Constructor (nextKey)
open IteratorDraft (arrayProto valuesId arrayIterProto)
open GeneratorMeta (ascii fn hidden)

def cursor (h : Memory) (src : ObjectId) : Answer :=
  let (i,t) := h.allocate {prototype := some arrayIterProto}
  let d := data t
  (.normal (.object i),save t {d with cursors := (i,(Indexed.start t src .value).cursor)::d.cursors})

def arrayOps : Indexed.Ops (Helper.Cell State) := Indexed.plain ⟨0,arrayProto⟩

def arrayNext (h : Memory) (i : ObjectId) (c : Indexed.Cursor) : Answer :=
  match Indexed.next arrayOps ⟨h,c⟩ with
  | none => stuck h
  | some (id,w) =>
    let d := data w.heap
    (.normal (.object id),save w.heap {d with cursors := (i,w.cursor)::d.cursors})

theorem array_step {h i c id t} (ok : arrayNext h i c = (.normal (.object id),t)) :
    ∃ w, Indexed.Step arrayOps ⟨h,c⟩ (id,w) ∧
      t = save w.heap {data w.heap with cursors := (i,w.cursor)::(data w.heap).cursors} := by
  rw [arrayNext] at ok
  split at ok
  · cases ok
  next _ w step =>
    cases ok
    exact ⟨w,Indexed.step_iff.mp step,rfl⟩

def reenter (h : Memory) (q : Request) (busy : Bool) : Answer :=
  let t := save h {data h with returns := (data h).returns+1}
  if !invokes t q then stuck t
  else match Helper.immediate 0 t q with
    | some (.typeError,u) => if busy then answer u .plain else stuck u
    | some (.normal v,u) => if !busy && doneResult u v .undef true then answer u .plain else stuck u
    | _ => stuck t

theorem reentry_resolved {h : Memory} {q a}
    (hit : Helper.immediate 0 h q = some a) (mode fmt lanes)
    (ops : Hooks (Helper.Cell State)) :
    ∃ response, Zip.Resumed ⟨ops,0,mode,fmt⟩ lanes h q response ∧ response.answer = a :=
  Zip.reentered hit

def counter (h : Memory) (e : TableEntry) (name : Text) (length : Nat) : Answer :=
  if e.closing then answer (log h (ascii "unexpected call " ++ name ++ ascii " return")) .empty
  else
    let d := data h
    let n := (findId e.self d.counters).getD 0 + 1
    let t := save h {d with counters := (e.self,n)::d.counters}
    answer (log t (ascii "call " ++ name ++ ascii " next")) (.result (decide (n > length)))

def dispatch (h : Memory) (e : TableEntry) : Answer :=
  match e.source with
  | .literal n r =>
    let m := if e.closing then r else n
    let t := match m.message with | none => h | some msg => log h msg
    answer t m.reply
  | .counter name length => counter h e name length
  | .reenter n q busy =>
    if e.closing then reenter h q busy else answer h n

def call : Calls (Helper.Cell State) := fun method self args h =>
  match self,args with
  | .object i, [] =>
    if method = valuesId then cursor h i
    else if method = cursorNext then
      match findId i (data h).cursors with
      | none => stuck h
      | some c => arrayNext h i c
    else
      match findId method (data h).methods with
      | none => stuck h
      | some entry => if entry.self = i then dispatch h entry else stuck h
  | _,_ => stuck h

def hooks : Hooks (Helper.Cell State) where
  call := call
  callable h id := id == valuesId || id == cursorNext || (findId id (data h).methods).isSome

theorem arity (method self x xs h) :
    (data (call method self (x::xs) h).2).invalid = true := by
  cases self <;> rfl

end JsProof.Test262.IteratorZip
