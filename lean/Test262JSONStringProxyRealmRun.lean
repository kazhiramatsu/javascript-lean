import Test262JSONStringProxyRealmHost

/-! IsArray runs inside the stringify builtin. A dead target fails
before any handler can transfer control to another realm. The
assertion compares constructor identities on the fresh error. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONStringProxyRealm
open Objects
open JSONStringRealm (State callable)
open JSONStringValue (Term evaluate)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

structure Program where
  handle : String
  target : Term
  input : Term
  remoteExpectation : Bool
  deriving Repr, Lean.ToExpr

def catches (h : State) (i : ObjectId) (expected : Bool) : Bool :=
  match Objects.get JSONReviver.noGetters h i (GeneratorMeta.key "constructor") (.object i) 2 with
  | some (.normal (.object actual),_) => decide (actual = loc expected .typeError)
  | _ => false

theorem catches_iff {h i r} (proof : Constructor h i r) {expected} :
    catches h i expected = true ↔ r = expected := by
  rw [catches,get_iff.mp (proof JSONReviver.noGetters)]
  exact ⟨fun found => same .typeError (of_decide_eq_true found),fun e =>
    decide_eq_true (congrArg (fun side => loc side .typeError) e)⟩

def run (p : Program) : Option Unit := do
  let s ← JSONStringProxy.declare start p.handle p.target .blank (.revoked true)
  guard (checkGlobal s.heap p.remoteExpectation)
  guard (checkEntry s.heap false)
  let (_,t) ← evaluate s.heap p.input
  let (.object proxy,h) ← evaluate t (.variableRef p.handle) | none
  let slot ← JSONStringProxy.findProxy s.slots proxy
  guard slot.foreign
  guard (decide (slot.link = .revoked))
  guard (!callable h proxy)
  let home ← owner (loc false .stringify)
  guard (intact h home)
  let (err,u) := h.allocate (exception home)
  guard (catches u err p.remoteExpectation)
  return ()

def check (p : Program) := (run p).isSome

structure Observation (p : Program) (s : JSONStringProxy.World)
    (h : State) (err : ObjectId) (u : State) : Prop where
  factory : Reads host 16 "global" (loc true .global) ∧
    Reads host (loc true .global) "Proxy" (loc true .proxy) ∧
    Reads host (loc true .proxy) "revocable" (loc true .revocable)
  setup : JSONStringProxy.Declaration start p.handle p.target .blank (.revoked true) s
  activeEntry : Entry s.heap false
  requested : Reads s.heap (loc p.remoteExpectation .global) "TypeError"
    (loc p.remoteExpectation .typeError)
  failure : ∃ v t proxy slot,
    evaluate s.heap p.input = some (v,t) ∧
    evaluate t (.variableRef p.handle) = some (.object proxy,h) ∧
    JSONStringProxy.findProxy s.slots proxy = some slot ∧ slot.foreign = true ∧
    slot.link = .revoked ∧
    JSONSetup.Run (JSONStringProxy.ops s.slots h) 64 0 h v (.object proxy) .undef (.typeError,h)
  localError : Built h false err u
  observed : Constructor u err p.remoteExpectation

def Verified (p : Program) := ∃ s h err u, Observation p s h err u

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : run p with
  | none => rw [ran] at ok; cases ok
  | some _ =>
    unfold run at ran
    obtain ⟨s,decl,ran⟩ := bind_some_iff.mp ran
    obtain ⟨_,request,ran⟩ := bind_some_iff.mp ran
    obtain ⟨_,entered,ran⟩ := bind_some_iff.mp ran
    obtain ⟨⟨v,t⟩,input,ran⟩ := bind_some_iff.mp ran
    obtain ⟨⟨proxy,h⟩,value,ran⟩ := bind_some_iff.mp ran
    cases proxy with
    | symbol | primitive => cases ran
    | object i =>
      obtain ⟨slot,found,ran⟩ := bind_some_iff.mp ran
      obtain ⟨_,remote,ran⟩ := bind_some_iff.mp ran
      obtain ⟨_,dead,ran⟩ := bind_some_iff.mp ran
      obtain ⟨_,objectOnly,ran⟩ := bind_some_iff.mp ran
      obtain ⟨home,own,ran⟩ := bind_some_iff.mp ran
      rw [active] at own
      cases own
      obtain ⟨_,saved,ran⟩ := bind_some_iff.mp ran
      obtain ⟨_,accepted,_⟩ := bind_some_iff.mp ran
      have made := built (acceptedGuard saved)
      have sameRealm := (catches_iff made.constructor).mp (acceptedGuard accepted)
      have revoked := of_decide_eq_true (acceptedGuard dead)
      have stops : JSONStringProxy.link s.slots i = .revoked := by
        rw [JSONStringProxy.link,found]; exact revoked
      have noncallable : callable h i = false := by
        have proof := acceptedGuard objectOnly
        cases tag : callable h i with
        | true => rw [tag] at proof; cases proof
        | false => rfl
      refine ⟨s,h,_,_,fetch,JSONStringProxy.declared decl,entry (acceptedGuard entered),
        expectedCtor (acceptedGuard request),?_,made,?_⟩
      · exact ⟨v,t,i,slot,input,value,found,acceptedGuard remote,revoked,
          JSONStringProxy.revoked_replacer h stops noncallable ..⟩
      · rw [← sameRealm]
        exact made.constructor

theorem local_identity {p} (proof : Verified p) : p.remoteExpectation = false := by
  obtain ⟨_,_,_,_,event⟩ := proof
  exact unique event.observed event.localError.constructor

end JsProof.Test262.JSONStringProxyRealm
