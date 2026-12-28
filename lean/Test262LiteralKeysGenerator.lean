import Test262LiteralKeysScan

/-!
A generator starts with a suspended body and resumes by the inherited next operation. The iterator result has distinct value and done data properties. An uncaught throw is abrupt and cannot be projected as a normal iterator result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralKeys
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)
open LiteralMethod (Probe)
open Classes.WithComputed (Prim keyOf)
inductive Frame where
  | start (xs : List Instr)
  | paused (p : Pause)
  | closed

structure Iterator where
  id : ObjectId
  frame : Frame

def create (h : Store) (name : Text) (xs : List Instr) : Option (Iterator × Store) := do
  let (f,t) := LiteralMethod.reserve h name 0 .generator
  let .object proto ← LiteralMethod.value t f (key "prototype") | none
  let (i,t) := t.allocate {prototype := some proto}
  pure (⟨i,.start xs⟩,t)

def advance (strict : Bool) (h : Store) (sent : Prim) : Frame → Option (Stop × Store)
  | .start body => start strict h body
  | .paused p => resume strict h p sent
  | .closed => some (.completed .undef,h)

theorem first_ignores_input (strict : Bool) (h : Store) (a b : Prim) (xs : List Instr) :
    advance strict h a (.start xs) = advance strict h b (.start xs) := rfl

def expose (i : ObjectId) (h : Store) (v : V) (done : Bool) (fr : Frame) :
    V × Iterator × Store :=
  let (j,t) := h.allocate (GeneratorMeta.resultObject v done)
  (.object j,⟨i,fr⟩,t)

def answer (i : ObjectId) : Stop × Store → V × Iterator × Store
  | (.paused v p,t) => expose i t v false (.paused p)
  | (.completed v,t) => expose i t v true .closed
  | (.raised v,t) => (v,⟨i,.closed⟩,t)

def invoke (strict : Bool) (h : Store) (it : Iterator) (sent : Prim) : Option (Stop × Store) := do
  let .some hit ← Objects.search h it.id (key "next") h.nodes.length | none
  let .data (.object id) .. := hit.descriptor | none
  guard (id == GeneratorMeta.Method.next.id)
  advance strict h sent it.frame

theorem invoked {strict h it sent pair} (ok : invoke strict h it sent = some pair) :
    ∃ hit a b c, Objects.Search h it.id (key "next") h.nodes.length (some hit) ∧
      hit.descriptor = .data (.object GeneratorMeta.Method.next.id) a b c ∧
      advance strict h sent it.frame = some pair := by
  obtain ⟨hit,found,ok⟩ := unpack ok
  cases hit with
  | none => cases ok
  | some hit =>
    change (match hit.descriptor with
      | .data (.object id) .. => _
      | _ => none) = _ at ok
    split at ok
    next id a b c desc =>
      obtain ⟨_,eq,ok⟩ := unpack ok
      have same : id = GeneratorMeta.Method.next.id := Nat.eq_of_beq_eq_true (GeneratorMeta.guarded eq)
      exact ⟨hit,a,b,c,Objects.search_iff.mpr found,by rw [← same]; exact desc,ok⟩
    next => cases ok

def next (strict : Bool) (h : Store) (it : Iterator) (sent : Prim)
    (done : Bool) : Option (V × Iterator × Store) := do
  let step ← invoke strict h it sent
  let (.object j,it,t) := answer it.id step | none
  match step.1 with
  | .raised _ => none
  | _ =>
    guard ((← LiteralMethod.value t j (key "done")) == GeneratorMeta.flag done)
    pure (← LiteralMethod.value t j (key "value"),it,t)

theorem projected (id : ObjectId) (h : Store) (x : V) (done : Bool) (fr : Frame) :
    ∃ j t, expose id h x done fr = (.object j,⟨id,fr⟩,t) ∧
      t.node j = some (GeneratorMeta.resultObject x done) ∧
      LiteralMethod.value t j (key "value") = some x ∧
      LiteralMethod.value t j (key "done") = some (GeneratorMeta.flag done) ∧
      t.extra = h.extra := by
  let obj := GeneratorMeta.resultObject x done
  let p := h.allocate obj
  have here : p.2.node p.1 = some obj := h.node_allocate _
  refine ⟨p.1,p.2,rfl,here,?_,?_,rfl⟩ <;>
    unfold LiteralMethod.value LiteralMethod.own <;> rw [here] <;> rfl

end JsProof.Test262.LiteralKeys
