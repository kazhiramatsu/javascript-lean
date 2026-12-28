import Test262LiteralMethodFrame

/-!
Invocation initializes parameters immediately and retains the exact receiver. The generator fragment performs one next and allocates its completed iterator result. A call with no matching protocol, or an attempt to run a body before that request, cannot pass the use check. Every registered concise method lacks [[Construct]].
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralMethod
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open AsyncActivation (Receiver)
open GeneratorMeta (unpack repack)

inductive Response where
  | returned (v : V)
  | suspended (id : ObjectId) (f : Frame)

def suspend (h : Store) (f : Frame) : Option (Response × Store) := do
  let .object proto ← value h f.id (key "prototype") | none
  let (id,t) := h.allocate {prototype := some proto}
  pure (.suspended id f,record t .suspend)

def invoke (h : Store) (id : ObjectId) (recv : Receiver) (args : List V) :
    Option (Response × Store) := do
  let (f,u) ← enter h id recv args
  match f.code.kind with
  | .generator => suspend u f
  | .ordinary | .setter | .getter => do
    let (v,t) ← execute u f
    pure (.returned v,t)
  | _ => none

def step (h : Store) (id : ObjectId) (f : Frame) : Option (V × Store) := do
  let .some hit ← Objects.search h id (key "next") h.nodes.length | none
  let .data (.object next) .. := hit.descriptor | none
  guard (next == GeneratorMeta.Method.next.id)
  let (v,t) ← execute h f
  let (i,w) := t.allocate (GeneratorMeta.resultObject v true)
  pure (.object i,w)

def use (h : Store) (requested : Bool) : Response → Option (V × Store)
  | .returned v => if requested then none else some (v,h)
  | .suspended i f => if requested then step h i f else none

def call (h : Store) (id : ObjectId) (recv : Receiver) (args : List V)
    (request : Bool) : Option (V × Store) := do
  let (r,t) ← invoke h id recv args
  use t request r

theorem delayed {h id recv args f u} (ok : Entered h id recv args f u)
    (gen : f.code.kind = .generator) (p : ObjectId)
    (found : value u id (key "prototype") = some (.object p)) :
    ∃ i t, invoke h id recv args = some (.suspended i f,t) ∧
      t.extra.names = u.extra.names ∧ t.extra.events = u.extra.events ++ [.suspend] ∧
      t.node i = some {prototype := some p} := by
  let item : Object := {prototype := some p}
  refine ⟨(u.allocate item).1,record (u.allocate item).2 .suspend,?_,rfl,rfl,u.node_allocate _⟩
  refine repack (enter_iff.mpr ok) ?_
  simp only [gen]
  have found' : value u f.id (key "prototype") = some (.object p) := by rw [ok.2.1]; exact found
  exact repack found' rfl

theorem requested {h i f x w} (ok : step h i f = some (x,w)) :
    ∃ hit v t, Objects.Search h i (key "next") h.nodes.length (some hit) ∧
      (∃ a b c, hit.descriptor = .data (.object GeneratorMeta.Method.next.id) a b c) ∧
      execute h f = some (v,t) ∧
      ∃ j, x = .object j ∧ w.node j = some (GeneratorMeta.resultObject v true) ∧
        w.extra = t.extra := by
  obtain ⟨hit,found,ok⟩ := unpack ok
  cases hit with
  | none => cases ok
  | some hit =>
    change (match hit.descriptor with
      | .data (.object next) .. => _
      | _ => none) = _ at ok
    split at ok
    next next a b c desc =>
      obtain ⟨_,eq,ok⟩ := unpack ok
      obtain ⟨⟨v,t⟩,body,ok⟩ := unpack ok
      cases ok
      have id : next = GeneratorMeta.Method.next.id := Nat.eq_of_beq_eq_true (GeneratorMeta.guarded eq)
      exact ⟨hit,v,t,Objects.search_iff.mpr found,
        ⟨a,b,c,by rw [← id]; exact desc⟩,body,_,rfl,t.node_allocate _,rfl⟩
    next => cases ok

theorem default_written {h : Store} {c : Closure Body} {v}
    (code : c.body = .reference) (bound : read h "await" = some v)
    (args : List V) (empty : args.head?.getD .undef = .undef) :
    init h c args = some ([v],record (save h "fromParam" v) .parameter) ∧
      read (record (save h "fromParam" v) .parameter) "fromParam" = some v ∧
      read (record (save h "fromParam" v) .parameter) "fromBody" = read h "fromBody" := by
  refine ⟨?_,saved ..,other _ _ (by decide : "fromBody" ≠ "fromParam")⟩
  rw [init,code]
  simp only [empty,ite_true]
  exact repack bound rfl

theorem body_written {h : Store} {f : Frame} {v}
    (code : f.code.body = .reference) (bound : read h "await" = some v) :
    execute h f = some (.undef,save (record h .body) "fromBody" v) ∧
      read (save (record h .body) "fromBody" v) "fromBody" = some v ∧
      read (save (record h .body) "fromBody" v) "fromParam" = read h "fromParam" := by
  refine ⟨?_,saved ..,other _ _ (by decide : "fromParam" ≠ "fromBody")⟩
  rw [execute,code]
  exact repack (show read (record h .body) "await" = some v from bound) rfl

def construct (h : Store) (id : ObjectId) : Option (Objects.Outcome Memory V) := do
  let _ ← retrieve id h.extra.methods
  pure (.typeError,h)

theorem nonconstructor {h t name c f} (ok : add h name c = some (f,t)) :
    construct t f = some (.typeError,t) :=
  repack (added ok).1 rfl

end JsProof.Test262.LiteralMethod
