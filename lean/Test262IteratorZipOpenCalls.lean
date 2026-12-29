import Test262IteratorZipOpenSite

/-!
Callbacks participate in ordinary Get, GetMethod, IteratorStep and
IteratorClose. A forwarding getOwnPropertyDescriptor trap uses the
actual target's own descriptor, and a thrown trap bypasses validation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipOpen
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (Memory Answer State data initial root routine symbol cursorNext helperProto answer log stuck)
open IteratorDraft (ctor arrayProto valuesId)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)

def outerNext (h : Memory) (cursor : ObjectId) (abort : Bool) : Answer :=
  if Indexed.read h cursor nextKey ≠ some (.object cursorNext) then stuck h
  else match IteratorZip.call cursorNext (.object cursor) [] h with
    | (.normal (.object id),t) =>
      if abort && decide (Indexed.read t id IteratorResult.doneKey = some (flag true)) then
        answer t (.raises .expected)
      else (.normal (.object id),t)
    | x => x

def perform (h : Memory) (self : V) (f : Closure) : Answer :=
  let h := match f.tag with | none => h | some tag => log h tag
  match f.body with
  | .returnsSelf => (.normal self,h)
  | .returnsValue v => (.normal v,h)
  | .literal reply => answer h reply
  | .outer id abort => outerNext h id abort
  | .result obj =>
    let (id,t) := h.allocate obj
    (.normal (.object id),t)

def hooks (b : Builder) : Hooks (Helper.Cell State) where
  call id self args h :=
    match IteratorZip.findId id b.functions with
    | none => IteratorZip.call id self args h
    | some f => if args.isEmpty then perform h self f else stuck h
  callable h id := (IteratorZip.findId id b.functions).isSome || IteratorZip.hooks.callable h id

def lookup (h : Memory) (id : ObjectId) :
    Proxies.Method → Outcome (Helper.Cell State) (Option ObjectId)
  | .own =>
    match Indexed.read h id (key "getOwnPropertyDescriptor") with
    | some (.object i) => (.normal (some i),h)
    | _ => (.typeError,(stuck h).2)
  | _ => (.normal none,h)

def report (q : Trap) (h : Memory) (fn handler target : ObjectId) (k : Key) :
    Outcome (Helper.Cell State) Proxies.Report :=
  if handler ≠ q.handler ∨ target ≠ q.target ∨
      Indexed.read h handler (key "getOwnPropertyDescriptor") ≠ some (.object fn) then
    (.typeError,(stuck h).2)
  else if k = .string q.failure then
    let (i,t) := h.allocate {prototype := some IteratorZip.expectedProto}
    (.throwValue (.object i),t)
  else match h.node target with
    | none => (.typeError,(stuck h).2)
    | some target => match target.own k with
      | none => (.normal .missing,h)
      | some d => (.normal (.full d),h)

def api (q : Trap) : Proxies.Hooks (Helper.Cell State) :=
  {Proxies.inert with
    link := fun _ id => if id = q.proxy then .live q.target q.handler else .ordinary
    lookup := lookup
    own := report q}

def access (b : Builder) : Option Trap → Zip.Access (Helper.Cell State)
  | none => Zip.ordinary (hooks b)
  | some q => {
      ownKeys := Proxies.keys (api q)
      own := Proxies.own (api q)
      read := fun h i k => Proxies.get (api q) (hooks b).call h i k (.object i) }

theorem target_throw {q : Trap} {h : Memory} {f}
    (distinct : q.target ≠ q.proxy)
    (got : Indexed.read h q.handler (key "getOwnPropertyDescriptor") = some (.object f)) :
    let (i,t) := h.allocate {prototype := some IteratorZip.expectedProto}
    Proxies.own (api q) h q.proxy (.string q.failure) = some (.throwValue (.object i),t) := by
  have unavailable : ¬(q.handler ≠ q.handler ∨ q.target ≠ q.target ∨
      Indexed.read h q.handler (key "getOwnPropertyDescriptor") ≠ some (.object f)) := by
    rintro (bad|bad|bad)
    · exact bad rfl
    · exact bad rfl
    · exact bad got
  unfold Proxies.own
  rw [Proxies.trapped_after_lookup (f := f) (h' := h) (handler := q.handler) (t := q.target)]
  · change (report q h f q.handler q.target (.string q.failure)).bind _ = _
    rw [report,ite_eq_right unavailable,ite_eq_left rfl]
    rfl
  · dsimp only [api]
    rw [ite_eq_left rfl]
  · dsimp only [api]
    rw [ite_eq_right distinct]
  · dsimp only [api]
    rw [lookup,got]
end JsProof.Test262.IteratorZipOpen
