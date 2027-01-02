import JModelProxyNamesClient

/-! Read the actual and expected arrays in lockstep using ordinary
Get with the original receiver. These reads are stationary, so they
also implement the observations that discard the post-state. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyListing
open Objects (Heap ObjectId Key Outcome Descriptor)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies (honorsKeys)
open Objects.Proxies.Presence (keyValue)
open Objects.Proxies.Forward.Names (API)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code named)
open ProxyCommit (Stage stage EndpointAt)
open Test262.ProxyNames (Model Observation realm asArray api strings)
open Test262.ProxyForward (targetId handlerId trapId resultId inert links readThrough)
open Test262.ProxyUpdate (Memory)
open Test262.GeneratorMeta (num)
open ProxyCommit (Command expect)
variable {h u t : Heap Memory} {k : Key} {ks xs ys : List Key}
  {i j : ObjectId} {p : Script}
open Test262.ProxyNames (test items)
open ProxyTransit (readPlain)

def demand (i : ObjectId) (k : Key) (v : V) (rest : Command Memory) : Command Memory :=
  (expect (readPlain k (.object i) inert i)
    (fun x => Test262.Properties.same x v)).bind (fun _ => rest)

theorem test_iff {v : V} :
    Runs machine (readPlain k (.object i) inert i) h (.normal v) h ↔ test h i k v = true := by
  unfold test Test262.ProxyForward.getThrough
  constructor
  · intro run
    rw [show readThrough k (.object i) inert h i = some (.normal v,h) from (ProxyTransit.read_plain k (.object i) (S:=Memory) inert i).mp run]
    exact (Test262.Properties.same_iff v v).mpr rfl
  · intro ok
    cases e : readThrough k (.object i) inert h i <;> rw [e] at ok
    · cases ok
    rename_i pair
    obtain ⟨c,u⟩ := pair
    cases c with
    | typeError | throwValue => cases ok
    | normal x =>
      cases (Test262.Properties.same_iff x v).mp ok
      have hit := (ProxyTransit.read_plain k (.object i) (S:=Memory) inert i).mpr e
      cases passive hit
      exact hit

theorem demanded {v rest} :
    Runs machine (demand i k v rest) h () t ↔
      test h i k v = true ∧ Runs machine rest h () t := by
  rw [demand,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,hit,last⟩
    have same := (ProxyCommit.equal (fun x => Test262.Properties.same_iff x v)).mp hit
    cases passive same
    exact ⟨test_iff.mp same,last⟩
  · rintro ⟨seen,last⟩
    exact ⟨(),_,(ProxyCommit.equal (fun x => Test262.Properties.same_iff x v)).mpr
      (test_iff.mpr seen),last⟩

def both (i j : ObjectId) (k : Key) (v : V) (rest : Command Memory) : Command Memory :=
  demand i k v (demand j k v rest)

def entries (i j pos : Nat) : List Key → Command Memory
  | [] => .done ()
  | k :: rest => both i j (indexKey pos) (keyValue k) (entries i j (pos+1) rest)

theorem entries_iff {pos} :
    Runs machine (entries i j pos ks) h () t ↔ items h i j pos ks = true ∧ h = t := by
  induction ks generalizing pos with
  | nil => rw [entries,items,Runs.done_iff]; exact ⟨fun a => ⟨rfl,a.2⟩,fun a => ⟨rfl,a.2⟩⟩
  | cons k ks ih =>
    rw [entries,both,demanded,demanded,ih,items,Bool.and_eq_true,Bool.and_eq_true,
      and_assoc,and_assoc]

end JsProof.JSCert.Registered.ProxyListing
