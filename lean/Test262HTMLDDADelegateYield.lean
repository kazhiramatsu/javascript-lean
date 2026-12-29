import Test262HTMLDDADelegateHeap

/-! The first generator request yields the exact result object of
next(undefined). The second consults only the corresponding inner
method and fails before looking for a completion flag. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.HTMLDDADelegate
open Objects
open HTMLDDAGetMethod (World tag logEvent)
open YieldDelegate (Record Request Receipt Exit Phase Trace transact transact_iff resume)

def record : Record := ⟨iter,.object nextId⟩

def request : Form → Request
  | .leave => ⟨.leave,blank⟩
  | .counter | .flag => ⟨.raise,blank⟩

def stopSite (f : Form) := YieldDelegate.Site.method (request f).method
def suspended (f : Form) : Receipt World := {
  outcome := .yield record (number f)
  state := advanced f
  events := [
    ⟨.get iter .iterator,.ok (.object methodId)⟩,
    ⟨.call .iterator iter (.object methodId) [],.ok self⟩,
    ⟨.get iter .next,.ok (.object nextId)⟩,
    ⟨.call (.method .next) iter (.object nextId) [.undef],.ok (.object (number f))⟩,
    ⟨.get (number f) .done,.ok (match current f with
      | none => .undef
      | some b => .primitive (.flag b))⟩]}

def stopped (f : Form) : Receipt World := {
  outcome := .abrupt (.typeError (stopSite f))
  state := logEvent (advanced f) (.call self [blank])
  events := [
    ⟨.get iter (request f).method.field,.ok tag⟩,
    ⟨.call (stopSite f) iter tag [blank],.ok (.primitive .null)⟩]}

def updates : List YieldDelegate.Event → Nat
  | [] => 0
  | e::es => match e.query with
    | .call _ _ (.object i) _ => if i = returnId then updates es + 1 else updates es
    | _ => updates es

theorem initial_yield (f : Form) :
    Trace (host f) (home f) (.method iter) (suspended f) := by
  cases f <;> exact transact_iff.mp rfl

theorem forwarded (f : Form) :
    Trace (host f) (advanced f) (resume record (request f)) (stopped f) := by
  cases f <;> exact transact_iff.mp rfl

theorem only_method (f : Form) {a b}
    (first : Trace (host f) (home f) (.method iter) a)
    (second : Trace (host f) a.state (resume record (request f)) b) :
    a.outcome = .yield record (number f) ∧
    b.outcome = .abrupt (.typeError (stopSite f)) ∧
    updates (a.events ++ b.events) = 0 ∧
    b.state.extra = [.call self [blank]] := by
  cases first.unique (initial_yield f)
  cases second.unique (forwarded f)
  cases f <;> exact ⟨rfl,rfl,rfl,rfl⟩

-- Only an actual abrupt exit of the indicated origin can answer
-- an assertion that expects a TypeError. A missing throw falls on
-- another path, with another site.
def delegated (f : Form) : Option (Bool × Bool) := do
  let a ← transact (host f) (home f) (.method iter)
  let .yield r _ := a.outcome | none
  let b ← transact (host f) a.state (resume r (request f))
  let .abrupt (.typeError site) := b.outcome | none
  return (decide (site = stopSite f),decide (0 < updates (a.events ++ b.events)))

theorem delegated_reports (f : Form) : delegated f = some (true,false) := by
  cases f <;> rfl

end JsProof.Test262.HTMLDDADelegate
