import Test262PromiseIdentitySelect

/-!
PromiseResolve returns the original object. The following member call retrieves its own then method with the same receiver. The two supplied script callbacks act synchronously. They are ordinary functions, and repeated calls execute repeatedly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseIdentity
open PromiseLift (Val Heap Event undef ctorKey thenKey target watch initialArg otherArg log read)

structure Local where
  saved : Val := undef
  rejects : Nat := 0
  deriving Repr

def value : Val := .object PromiseLift.payload

def Local.act (s : Local) : Channel → Local
  | .resolve yes => {s with saved := if yes then value else undef}
  | .reject => {s with rejects := s.rejects+1}

def Channel.event : Channel → Event
  | .resolve yes => .invoke initialArg undef (if yes then [value] else [])
  | .reject => .invoke otherArg undef []

def custom (s : Local) (h : Heap) : List Channel → Local × Heap
  | [] => (s,h)
  | op :: xs => custom (s.act op) (log h op.event) xs

def count : List Channel → Nat
  | [] => 0
  | .resolve _ :: rest => count rest
  | .reject :: rest => 1 + count rest

def lastValue (before : Val) : List Channel → Val
  | [] => before
  | .resolve yes :: rest => lastValue (if yes then value else undef) rest
  | .reject :: rest => lastValue before rest

theorem custom_exact (s : Local) (h : Heap) (body : List Channel) :
    let out := custom s h body
    out.1.saved = lastValue s.saved body ∧ out.1.rejects = s.rejects + count body ∧
    out.2.nodes = h.nodes ∧ out.2.extra.ledger = h.extra.ledger ∧
    out.2.extra.trace = h.extra.trace ++ body.map Channel.event := by
  induction body generalizing s h with
  | nil => exact ⟨rfl,rfl,rfl,rfl,(List.append_nil _).symm⟩
  | cons op xs ih =>
    obtain ⟨saved,total,nodes,kept,trace⟩ := ih (s.act op) (log h op.event)
    refine ⟨?_,?_,nodes,kept,?_⟩
    · cases op <;> exact saved
    · cases op
      · exact total
      · exact total.trans (Nat.add_assoc _ _ _)
    · rw [List.map_cons]
      exact trace.trans (List.append_assoc _ [op.event] _)

def called (body : List Channel) : Option (Local × Heap) := do
  let h ← replace (initial false) thenKey (.object watch)
  let ⟨t,.normal (.object base),none⟩ ← resolve h owner | none
  let (.normal (.object fn),u) ← read t base thenKey (.object base) | none
  guard (fn == watch)
  return custom {} (log u (.invoke fn (.object base) [.object initialArg,.object otherArg])) body

def beforeCall :=
  let h := setField false thenKey (.object watch)
  let t := log h (.read ctorKey source)
  let u := log t (.read thenKey source)
  log u (.invoke watch source [.object initialArg,.object otherArg])

theorem direct_call (body : List Channel) : called body = some (custom {} beforeCall body) := rfl

theorem direct_order (body : List Channel) :
    let out := custom {} beforeCall body
    out.2.extra.trace =
      [.read ctorKey source,.read thenKey source,
       .invoke watch source [.object initialArg,.object otherArg]] ++ body.map Channel.event ∧
    out.2.extra.ledger.queue = [] ∧ out.2.extra.ledger.unhandled = [] ∧
    out.2.extra.ledger.lookup 0 = some (.settled Async.unitResult) := by
  obtain ⟨_,_,_,preserved,trace⟩ := custom_exact {} beforeCall body
  refine ⟨trace,?_,?_,?_⟩ <;> rw [preserved] <;> rfl

def Claim.holds (s : Local) : Claim → Bool
  | .value yes => decide (s.saved = (if yes then PromiseIdentity.value else undef))
  | .rejects n => s.rejects == n

end JsProof.Test262.PromiseIdentity
