import Test262TemporalNowBindings

/-!
All predicates on a single result use the heap produced by the call.
Instance membership uses ordinary constructor prototype lookup and
identity in the prototype chain. Internal slots are needed for getters.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNow
open Objects Objects.Temporal Objects.Temporal.Now
open GeneratorMeta (key str flag V)
open TemporalBuiltin (Paths Resolved ValueSlot PrototypeSlot)

variable {S : Type} {r : Realm} {k : Now.Kind} {w t : World S}
  {x : Sample k} {i : ObjectId} {cs : List Claim} {saved : Bool}

def ZoneRead (s : Bool) (r : Realm) (t : World S) :=
  Resolved s t.heap r.root r.zone (path "timeZoneId") ∧
  Field.zone.result = str "UTC"

def Claim.Holds (s : Bool) (r : Realm) (k : Now.Kind) (t : World S)
    (i : ObjectId) (saved : Bool) : Claim → Prop
  | .instanceOf f =>
    Resolved s t.heap r.root (r.proto f) (.instanceProto f.name) ∧
    Lineage.contains t.heap i (r.proto f) = some true ∧ Reach t.heap i (r.proto f)
  | .literal a text => ReadField r k t i a ∧ a.result = .primitive (.text text)
  | .current => ReadField r k t i .zone ∧ ZoneRead s r t
  | .saved => ReadField r k t i .zone ∧ saved = true

def Observed (s : Bool) (r : Realm) (k : Now.Kind) (t : World S)
    (i : ObjectId) (saved : Bool) (cs : List Claim) :=
  cs ≠ [] ∧ ∀ c, c ∈ cs → Claim.Holds s r k t i saved c

theorem selected {c : Claim} (mem : c ∈ cs)
    (ok : cs.all (Claim.check k saved) = true) : Claim.check k saved c = true := by
  induction mem with
  | head => rw [List.all_cons,Bool.and_eq_true] at ok; exact ok.1
  | tail _ _ ih => rw [List.all_cons,Bool.and_eq_true] at ok; exact ih ok.2

theorem observe (s : Bool) (live : Live r k t)
    (created : Obtained w r.proto k x i t) (ok : checks k saved cs = true) :
    Observed s r k t i saved cs := by
  rw [checks,Bool.and_eq_true] at ok
  refine ⟨?_,?_⟩
  · intro e; rw [e] at ok; cases ok.1
  intro c mem
  have h := selected mem ok.2
  cases c with
  | instanceOf f =>
    have eq : f = k.family := of_decide_eq_true h
    subst f
    have hit := created.member
    exact ⟨(live.read s).2.2,hit,(Lineage.contains_iff hit).mp rfl⟩
  | literal a text =>
    rw [Claim.check,Bool.and_eq_true] at h
    exact ⟨field live created h.1,of_decide_eq_true h.2⟩
  | current => exact ⟨field live created h,(live.read s).2.1,rfl⟩
  | saved =>
    rw [Claim.check,Bool.and_eq_true] at h
    exact ⟨field live created h.2,h.1⟩


end JsProof.Test262.TemporalNow
