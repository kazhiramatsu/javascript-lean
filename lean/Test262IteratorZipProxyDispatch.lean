import Test262IteratorZipProxySyntax
import Test262SymbolData

/-!
Forwarding traps operate on the underlying ordinary target.
Each operation checks the actual handler identity, trap function,
target and receiver and revalidates the resulting proxy invariant.
An omitted override corresponds to allowProxyTraps' failure callback
and cannot produce a successful observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipRows (iteratorMethod)
open Objects.Proxies (Link Report)

def link (h : Memory) (id : ObjectId) : Link :=
  match byProxy h id with
  | some q => .live q.target q.handler
  | none => .ordinary

def select (h : Memory) (handler : ObjectId) (m : Proxies.Method) :
    Outcome State (Option ObjectId) :=
  match (asKey m).bind (Indexed.read h handler) with
  | some (.object f) => (.normal (some f),h)
  | _ => abort h

def details (h : Memory) (f handler target : ObjectId) (m : Proxies.Method) : Option Live := do
  let q ← byHandler h handler
  guard (q.handler = handler ∧ q.target = target)
  guard (f = (trap q.style m).id ∧ f ≠ Fn.bomb.id)
  return q

def noCalls : Calls State := fun _ _ _ h => abort h

def displayed : Key → Option Text
  | .string s => some s
  | .symbol i => if i = symbol then
      some (SymbolPrototype.descriptive (some Symbols.Constant.iterator.description)) else none

theorem displayed_iterator : displayed (.symbol symbol) = some (ascii "Symbol(Symbol.iterator)") := rfl

def accessTag (style : Style) (k : Key) : Option Text := do
  let s ← displayed k
  match style with
  | .raw =>
    let .string _ := k | none
    return s
  | .flat name => return name ++ ascii "::" ++ s
  | .record name => return name ++ ascii "::[[Get]](" ++ s ++ ascii ")"
  | _ => none

def forward (h : Memory) (f handler target : ObjectId) (k : Key) (receiver : V) :
    Option Answer := do
  let q ← details h f handler target .read
  guard (decide (receiver = .object q.proxy))
  let msg ← accessTag q.style k
  let t := record h msg
  get noCalls t target k receiver t.nodes.length

theorem forwarded {h f handler target k receiver out}
    (ok : forward h f handler target k receiver = some out) :
    ∃ q msg, details h f handler target .read = some q ∧ receiver = .object q.proxy ∧
      accessTag q.style k = some msg ∧ Get noCalls (record h msg) target k receiver
        (record h msg).nodes.length out := by
  obtain ⟨q,site,ok⟩ := unpack ok
  obtain ⟨_,self,ok⟩ := unpack ok
  obtain ⟨msg,tag,ok⟩ := unpack ok
  exact ⟨q,msg,site,of_decide_eq_true (guarded self),tag,get_iff.mpr ok⟩

def report (h : Memory) (f handler target : ObjectId) (k : Key) :
    Option (Outcome State Report) := do
  let q ← details h f handler target .own
  let .record name := q.style | none
  let s ← displayed k
  let t := record h (name ++ ascii "::[[GetOwnProperty]](" ++ s ++ ascii ")")
  let o ← t.node target
  return (.normal ((o.own k).elim .missing .full),t)

def names (h : Memory) (f handler target : ObjectId) : Option (Outcome State (List Key)) := do
  let q ← details h f handler target .keys
  let msg ← match q.style with
    | .record name => some (name ++ ascii "::[[OwnPropertyKeys]]}")
    | .keys msg => some msg
    | _ => none
  let t := record h msg
  let o ← t.node target
  return (.normal o.ownKeys,t)

def api : Proxies.Hooks State :=
  {Proxies.inert with
    link := link
    lookup := select
    keys := fun h f m t => (names h f m t).getD (abort h)
    own := fun h f m t k => (report h f m t k).getD (abort h)
    read := fun h f m t k s => (forward h f m t k s).getD (abort h)}

def via (h : Memory) (i : ObjectId) (k : Key) : Answer :=
  match byProxy h i with
  | none => abort h
  | some _ => (Proxies.get api noCalls h i k (.object i)).getD (abort h)

theorem real_trap {h i k} (valid : (via h i k).2.extra.failed = false) :
    ∃ q, byProxy h i = some q ∧ link h i = .live q.target q.handler ∧
      Proxies.get api noCalls h i k (.object i) = some (via h i k) := by
  rw [via] at valid ⊢
  cases atProxy : byProxy h i with
  | none => rw [atProxy] at valid; cases valid
  | some q =>
    refine ⟨q,rfl,?_,?_⟩
    · rw [link,atProxy]
    · rw [atProxy] at valid
      cases hit : Proxies.get api noCalls h i k (.object i) with
      | none => rw [hit] at valid; cases valid
      | some a => rfl

end JsProof.Test262.IteratorZipProxy
