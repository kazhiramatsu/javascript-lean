import FlowPromiseLiftLookup
import FlowClassOrdinarySet
import FlowLinearQuery
import Test262PromiseIdentitySelect

/-! Constructor replacement uses ordinary assignment. A primitive receiver
is rejected before any read. A matching constructor preserves identity.
A mismatch allocates once and captures then before returning to the script. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseIdentityComposition
open PromiseIdentity
open Objects (ObjectId Key)
open PromiseLift (Val Heap target native builtin thenKey ctorKey initialArg otherArg log)
open PromiseLiftComposition (access access_eq)
open Flow.Linear
open Flow.Linear.Query (eval)

def assign (k : Key) (v : Val) : Code Heap Unit :=
  (Flow.OrdinaryAccess.set PromiseLiftComposition.fire target k v source 4).bind fun
    | .normal true => .done ()
    | _ => .blocked "replacement failed"

theorem assign_eq (k : Key) (v : Val) (h : Heap) : store (assign k v) h = replace h k v := by
  rw [assign,store_bind,effect_of_implements (Flow.OrdinaryAccess.set_iff
    PromiseLiftComposition.dispatches target k v source 4),replace]
  rcases Objects.set PromiseLift.calls h target k v source 4 with _|⟨r,t⟩
  · rfl
  cases r with
  | normal b => cases b <;> rfl
  | _ => rfl

def allocateOne : Code Heap ObjectId :=
  .read fun h =>
    let (id,t) := h.allocate {prototype := some PromiseLift.proto}
    .write t (.read fun u => .write (update u u.extra.ledger.alloc) (.done id))

theorem allocate_eq (h : Heap) : effect allocateOne h = some (allocate h) := rfl

def delay : Code Heap Started :=
  .read fun h => allocateOne.bind fun id => (access target thenKey source).bind fun
    | .normal (.object fn) =>
      insist (fn == builtin) <| .read fun u =>
        .done ⟨u,.normal (.object id),some ⟨target,h.extra.ledger.fresh,fn⟩⟩
    | _ => .blocked "expected then"

def paired (x : Started) := (x,x.heap)

theorem delay_eq (h : Heap) : effect delay h = (defer h).map paired := by
  rw [delay,effect,sequence,allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [sequence,access_eq,defer]
  generalize allocate h = p
  obtain ⟨id,t⟩ := p
  dsimp only
  rcases PromiseLift.read t target thenKey source with _|⟨r,u⟩
  · rfl
  cases r with
  | normal v =>
    cases v with
    | object fn =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases (fn == builtin) <;> rfl
    | _ => rfl
  | _ => rfl

def start : Val → Code Heap Started
  | .object id =>
    insist (id == native) <| (access target ctorKey source).bind fun
      | .normal c =>
        if c == owner then .read fun t => .done ⟨t,.normal source,none⟩ else delay
      | _ => .blocked "constructor read"
  | _ => .read fun h => .done ⟨h,.typeError,none⟩

theorem start_eq (v : Val) (h : Heap) : effect (start v) h = (resolve h v).map paired := by
  cases v with
  | object id =>
    rw [start,resolve]
    cases (id == native) with
    | false => rfl
    | true =>
      rw [insist,ite_eq_left rfl,sequence,access_eq,
        show (guard (true = true) : Option Unit) = some () by rfl]
      dsimp only [Option.bind_eq_bind,Option.bind]
      rcases PromiseLift.read h target ctorKey source with _|⟨r,u⟩
      · rfl
      cases r with
      | normal c =>
        dsimp only [Option.bind]
        cases (c == owner) with
        | true => rfl
        | false => exact delay_eq u
      | _ => rfl
  | _ => rfl

end JsProof.Test262.PromiseIdentityComposition
