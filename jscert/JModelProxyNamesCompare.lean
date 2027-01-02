import JModelProxyNamesReadback

/-! Compare the two arrays after allocating the observable result.
The trap-returned array is reused only by the dedicated result case.
The other comparison allocates a fresh expected array. -/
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

def compare (actual expected : List Key) (result : Bool) : Command Memory :=
  .read fun h =>
    let (i,u) := h.allocate (asArray actual)
    let (j,t) := if result then (resultId,u) else u.allocate (asArray expected)
    .write t (both i j lengthKey (num expected.length) (entries i j 0 expected))

def names (ks : List Key) (a b : Values.Text) (n : Nat) : Command Memory :=
  .read fun h =>
    let (i,u) := h.allocate (asArray (strings ks))
    .write u (demand i (indexKey 0) (.primitive (.text a))
      (demand i (indexKey 1) (.primitive (.text b)) (demand i lengthKey (num n) (.done ()))))

theorem start_read {code : Heap Memory → Command Memory} :
    (∃ t, Runs machine (.read code) h () t) ↔ ∃ t, Runs machine (code h) h () t :=
  exists_congr fun _ => Runs.read_iff

theorem compared {result : Bool} :
    (∃ t, Runs machine (compare xs ys result) h () t) ↔
      Test262.ProxyNames.compare h xs ys result = true := by
  unfold compare Test262.ProxyNames.compare
  rw [start_read]
  generalize h.allocate (asArray xs) = fresh
  obtain ⟨i,u⟩ := fresh
  dsimp only
  generalize (if result then (resultId,u) else u.allocate (asArray ys)) = other
  obtain ⟨j,t⟩ := other
  dsimp only
  rw [Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨out,run⟩
    rw [Runs.write_iff,both,demanded,demanded,entries_iff] at run
    exact ⟨⟨run.1,run.2.1⟩,run.2.2.1⟩
  · rintro ⟨⟨a,b⟩,rest⟩
    refine ⟨t,?_⟩
    rw [Runs.write_iff,both,demanded,demanded,entries_iff]
    exact ⟨a,b,rest,rfl⟩

theorem by_name {a b n} :
    (∃ t, Runs machine (names ks a b n) h () t) ↔ Test262.ProxyNames.byName h ks a b n = true := by
  unfold names Test262.ProxyNames.byName
  rw [start_read]
  generalize h.allocate (asArray (strings ks)) = fresh
  obtain ⟨i,u⟩ := fresh
  dsimp only
  rw [Bool.and_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨t,run⟩
    rw [Runs.write_iff,demanded,demanded,demanded] at run
    exact ⟨⟨run.1,run.2.1⟩,run.2.2.1⟩
  · rintro ⟨⟨x,y⟩,last⟩
    refine ⟨u,?_⟩
    rw [Runs.write_iff,demanded,demanded,demanded]
    exact ⟨x,y,last,.done⟩

end JsProof.JSCert.Registered.ProxyListing
