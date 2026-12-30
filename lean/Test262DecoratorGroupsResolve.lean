import Test262DecoratorGroupsPrivate

/-!
The draft stores the evaluated Reference Record or returned value.
Record the origin rather than converting it to an arbitrary this argument.
No accepted callback examines its receiver. The factory runs during
evaluation and creates a fresh arrow on each call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DecoratorGroups
open JsProof.Objects
open JsProof.Values (Datum Text)
open Classes (Store)

inductive Origin where
  | binding (name : Label)
  | member (base : ObjectId) (name : Label)
  | hidden (owner : ObjectId) (name : Label)
  | returned (factory : ObjectId)
  deriving Repr, DecidableEq

structure Entry where
  origin : Origin
  callback : ObjectId
  deriving Repr, DecidableEq

structure Saved where
  expr : Expr
  entry : Entry
  deriving Repr, DecidableEq

def absent : Calls Classes.Memory := fun _ _ _ h => (.typeError,h)

def memberRead (h : Store) (id : ObjectId) (n : Label) : Option ObjectId := do
  let (.normal (.object f),_) ← Objects.get absent h id (.string n.units) (.object id) h.nodes.length
    | none
  some f

theorem member_read {h id n f} (ok : memberRead h id n = some f) :
    ∃ t, Get absent h id (.string n.units) (.object id) h.nodes.length
      (.normal (.object f),t) := by
  unfold memberRead at ok
  cases e : Objects.get absent h id (.string n.units) (.object id) h.nodes.length with
  | none => rw [e] at ok; cases ok
  | some pair =>
    obtain ⟨v,t⟩ := pair
    rw [e] at ok
    cases v with
    | normal x =>
      cases x with
      | object j => cases ok; exact ⟨t,get_iff.mpr e⟩
      | _ => cases ok
    | _ => cases ok

/-- In all accepted scripts a successful property lookup reads a data
    property. Even on a malformed heap the absent getter cannot mutate it. -/
def resolve (w : World) (e : Expr) : Option (Entry × World) :=
  match e.form with
  | .identifier | .parens => do
    let id ← w.bound e.name
    some (⟨.binding e.name,id⟩,w)
  | .property => do
    let base ← w.member
    let id ← memberRead w.heap base e.name
    some (⟨.member base e.name,id⟩,w)
  | .privateRef => do
    let o ← w.owner
    let .normal f := privateGet w.heap o o e.name | none
    some (⟨.hidden o e.name,f⟩,w)
  | .call => do
    let factory ← w.bound e.name
    let .factory ← w.code factory | none
    let (f,t) := w.create (functionObject [] 0) .arrow
    some (⟨.returned factory,f⟩,t)

theorem parenthesized (w : World) (n : Label) :
    resolve w ⟨.parens,n⟩ = resolve w ⟨.identifier,n⟩ := rfl

theorem static_callback {w : World} {owner : ObjectId} {n : Label} {f : ObjectId}
    (visible : w.owner = some owner)
    (slot : Classes.findSlot w.heap (address owner owner n) = some (.method f)) :
    resolve w ⟨.privateRef,n⟩ = some (⟨.hidden owner n,f⟩,w) := by
  unfold resolve
  rw [visible]
  change (match privateGet w.heap owner owner n with
          | .normal g => some (Entry.mk (.hidden owner n) g,w)
          | _ => none) = _
  rw [privateGet_iff.mpr slot]

theorem new_arrow {w : World} {factory : ObjectId} {n : Label}
    (bound : w.bound n = some factory) (callable : w.code factory = some .factory) :
    ∃ t, resolve w ⟨.call,n⟩ = some (⟨.returned factory,w.heap.nodes.length⟩,t) ∧
      t.code w.heap.nodes.length = some .arrow ∧ t.heap.nodes.length = w.heap.nodes.length+1 := by
  refine ⟨(w.create (functionObject [] 0) .arrow).2,?_,lookup_created ..,(fresh_created ..).2⟩
  unfold resolve
  rw [bound]
  change (do
    let .factory ← w.code factory | none
    let (f,t) := w.create (functionObject [] 0) .arrow
    some (Entry.mk (.returned factory) f,t)) = _
  rw [callable]
  rfl

/-- Evaluate left-to-right, retaining source order here. Application
    below reverses this list once, which realizes Prepend in the draft. -/
def evaluate : World → ListAt → Option (List Saved × World)
  | w,[] => some ([],w)
  | w,e::es => do
    let (entry,t) ← resolve w e
    let (rest,u) ← evaluate t es
    some (⟨e,entry⟩::rest,u)

inductive Evaluated : World → ListAt → List Saved → World → Prop where
  | done : Evaluated w [] [] w
  | next : resolve w e = some (entry,t) → Evaluated t es rest u →
      Evaluated w (e::es) (⟨e,entry⟩::rest) u

theorem Evaluated.run (ok : Evaluated w es ds t) : evaluate w es = some (ds,t) := by
  induction ok with
  | done => rfl
  | @next w e entry t es rest u saw _ ih =>
    rw [evaluate,saw]
    change (do
      let (xs,v) ← evaluate t es
      some (Saved.mk e entry::xs,v)) = _
    rw [ih]
    rfl

theorem evaluate_iff {w es ds t} : evaluate w es = some (ds,t) ↔ Evaluated w es ds t := by
  refine ⟨?_,Evaluated.run⟩
  induction es generalizing w ds t with
  | nil =>
    intro h
    cases h
    exact .done
  | cons e es ih =>
    intro h
    rw [evaluate] at h
    cases a : resolve w e with
    | none => rw [a] at h; cases h
    | some pair =>
      obtain ⟨entry,u⟩ := pair
      rw [a] at h
      change (do
        let (rest,v) ← evaluate u es
        some (Saved.mk e entry::rest,v)) = _ at h
      cases b : evaluate u es with
      | none => rw [b] at h; cases h
      | some pair =>
        obtain ⟨rest,v⟩ := pair
        rw [b] at h
        cases h
        exact .next a (ih b)

theorem Evaluated.order (ok : Evaluated w es ds t) : ds.map Saved.expr = es := by
  induction ok with
  | done => rfl
  | next _ _ ih => exact congrArg (List.cons _) ih

end JsProof.Test262.DecoratorGroups
