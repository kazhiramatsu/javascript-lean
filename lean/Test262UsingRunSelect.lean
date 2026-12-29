import Test262ResourceEffectRegister

/-!
Lexical AddDisposableResource for object values. Capture method identity at initialization. Only a nullish asynchronous method causes a second GetMethod. No later getter is involved in dispatch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UsingRun
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ResourcePromise (World)
open ResourceStack (Family gate)
open ResourceEffect (Env Frame)
open Resources (Entry Invocation)
abbrev Hooks := Resources.Lookup ResourcePromise.Data
abbrev Saved := Resources.Pending V

structure Ticket where
  receiver : ObjectId
  target : ObjectId
  wrapped : Bool
  deriving Repr, DecidableEq

def Ticket.entry (t : Ticket) : Entry :=
  if t.wrapped then .wrapped t.target t.receiver else .use t.target t.receiver

def Ticket.call (t : Ticket) : Invocation := ⟨t.target,.object t.receiver,[]⟩

def capture (ops : Hooks) (k : Family) (i : ObjectId) (h : World) :
    Option (Ticket × World) := do
  match ← Resources.fetch ops k i h with
  | (.normal (some f),t) => return (⟨i,f,false⟩,t)
  | (.normal none,t) =>
    guard (k = .async)
    let (.normal (some f),u) ← Resources.fetch ops .sync i t | none
    return (⟨i,f,true⟩,u)
  | _ => none

inductive Captured (ops : Hooks) (k : Family) (i : ObjectId) (h : World) :
    Ticket → World → Prop where
  | direct : Resources.Fetched ops k i h (.normal (some f),t) →
      Captured ops k i h ⟨i,f,false⟩ t
  | adapted : k = .async → Resources.Fetched ops .async i h (.normal none,t) →
      Resources.Fetched ops .sync i t (.normal (some f),u) →
      Captured ops k i h ⟨i,f,true⟩ u

theorem captured {ops k i h ticket u}
    (ok : capture ops k i h = some (ticket,u)) : Captured ops k i h ticket u := by
  obtain ⟨⟨c,t⟩,read,more⟩ := unpack ok
  cases c with
  | normal m =>
    cases m with
    | some f => cases more;exact .direct (Resources.fetch_iff.mp read)
    | none =>
      obtain ⟨_,kind,more⟩ := unpack more
      obtain ⟨⟨c,v⟩,next,last⟩ := unpack more
      have isAsync : k = .async := gate.mp kind
      subst k
      cases c with
      | normal n =>
        cases n <;> cases last
        exact .adapted rfl (Resources.fetch_iff.mp read) (Resources.fetch_iff.mp next)
      | _ => cases last
  | _ => cases more

theorem Captured.selection {ops k i h x t} (ok : Captured ops k i h x t) :
    x.receiver = i ∧ Resources.select ops k (.object i) h = some (.normal (some x.entry),t) := by
  cases ok with
  | direct read => exact ⟨rfl,Resources.chosen read⟩
  | adapted a read fallback =>
    cases a
    exact ⟨rfl,Resources.fallback read fallback⟩

def register (env : Env) (ops : Hooks) (k : Family) :
    List String → List Ticket → World → Option (List Ticket × World)
  | [],stack,h => some (stack,h)
  | name::rest,stack,h => do
    let i ← ResourceEffect.ref env h name
    let (x,t) ← capture ops k i h
    register env ops k rest (x::stack) t

inductive Initialized (env : Env) (ops : Hooks) (k : Family) :
    List String → World → List Ticket → World → Prop where
  | nil : Initialized env ops k [] h [] h
  | cons : ResourceEffect.ref env h name = some i → Captured ops k i h item u →
      Initialized env ops k tail u xs t → Initialized env ops k (name::tail) h (item::xs) t

theorem Initialized.length {env ops k names h xs t}
    (ok : Initialized env ops k names h xs t) : xs.length = names.length := by
  induction ok with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

theorem registered {env ops k names h stack out t}
    (ok : register env ops k names stack h = some (out,t)) :
    ∃ xs, Initialized env ops k names h xs t ∧ out = xs.reverse ++ stack := by
  induction names generalizing h stack with
  | nil => cases ok; exact ⟨[],.nil,rfl⟩
  | cons name tail ih =>
    obtain ⟨i,id,rest⟩ := unpack ok
    obtain ⟨⟨item,u⟩,first,last⟩ := unpack rest
    obtain ⟨xs,steps,eq⟩ := ih last
    refine ⟨item::xs,.cons id (captured first) steps,?_⟩
    rw [eq,List.reverse_cons,List.append_assoc]
    rfl

end JsProof.Test262.UsingRun
