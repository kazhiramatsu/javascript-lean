import JModelProxyDelegatePairBuild

/-! A separate executable obligation for the accessor on the
derived prototype. It requires the inherited descriptor itself,
so a data property containing true is insufficient. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyDelegated
open Objects (Heap ObjectId Key Outcome)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies.Forward (Arguments listSite)
open Objects.BoundForward (Call)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open ProxyTransit (V named)
open ProxyCaller (get)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (inert callId targetId contextId arrayProto links outerId otherId)
open Test262.GeneratorMeta (num key unpack repack guarded)
open Test262.ProxyDelegate
variable {h u t : Memory} {i j : ObjectId} {v : V}
  {body : Call State} {self : V} {args : List V}
variable {kind : Creator} {xs ys : List Nat} {n : Nat} {out : List V}

def getter : Objects.Found :=
  ⟨subProto,.accessor (some getterId) none false true⟩

def checkAt (kind : Creator) (h : Memory) (i : ObjectId) : Bool :=
  decide (i ≠ subProto) &&
    decide (Objects.search h i (key kind.mark) h.nodes.length = some (some getter))

def Asserted (kind : Creator) (h : Memory) (i : ObjectId) :=
  i ≠ subProto ∧ Objects.Search h i (key kind.mark) h.nodes.length (some getter) ∧
  seeMark getterId (.object i) [] h = (.normal (.primitive (.flag true)),h) ∧
  Objects.Get seeMark h i (key kind.mark) (.object i) h.nodes.length
    (.normal (.primitive (.flag true)),h) ∧
  Stage (ProxyTransit.get seeMark (key kind.mark) (.object i) i) h (.primitive (.flag true)) h

theorem asserted : checkAt kind h i = true ↔ Asserted kind h i := by
  rw [checkAt,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,← Objects.search_iff]
  constructor
  · rintro ⟨other,search⟩
    have call : seeMark getterId (.object i) [] h =
        (.normal (.primitive (.flag true)),h) := rfl
    have hit : Objects.Get seeMark h i (key kind.mark) (.object i) h.nodes.length
        (.normal (.primitive (.flag true)),h) := by
      refine ⟨_,search,?_⟩
      rw [← call]
      exact .getter
    exact ⟨other,search,call,hit,stage.mpr ((ProxyTransit.get_iff _ _ _ _).mpr
      (Objects.get_iff.mp hit))⟩
  · exact fun a => ⟨a.1,a.2.1⟩

def lastSite (kind : Creator) (h : Memory) (xs ys : List Nat) :
    Option (ObjectId × Memory) := do
  let target := firstTarget kind
  let (.normal _,b) ← Objects.Proxies.Forward.construct (machineFor kind) 3 h
    target (xs.map num) target | none
  let (arr,u) ← place b (ys.map num)
  let (.normal (.object id),t) ← reflectedSite kind ys arr u | none
  return (id,t)

theorem last_site (done : CreatedAt kind h xs ys n out i t) :
    lastSite kind h xs ys = some (i,t) := by
  obtain ⟨_,_,_,_,_,_,one,_,site,two,_⟩ := done
  exact repack (built.mp one) (repack (placed.mp site) (repack ((recovers site).mp two) rfl))

theorem unique {m observations} (one : CreatedAt kind h xs ys n out i t)
    (two : CreatedAt kind h xs ys m observations j u) : i = j ∧ t = u :=
  Prod.mk.inj (Option.some.inj ((last_site one).symm.trans (last_site two)))

def inspectCreation (kind : Creator) (h : Memory) (xs ys : List Nat) : Bool :=
  (lastSite kind h xs ys).any fun endSite => checkAt kind endSite.2 endSite.1

theorem proofAt (done : CreatedAt kind h xs ys n out i t) :
    inspectCreation kind h xs ys = true ↔ Asserted kind t i := by
  rw [inspectCreation,last_site done]
  exact asserted

end JsProof.JSCert.Registered.ProxyDelegated
