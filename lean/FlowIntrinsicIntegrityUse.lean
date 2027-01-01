import FlowIntrinsicIntegrityQuery

/-!
Writing an alias and writing a query result have opposite orders. In
the former, the query receives the value re-read from the new state.
In the latter, the value actually computed by the query is published
before any comparison with the assertion's expected result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicIntegrityComposition
open Objects IntrinsicIntegrity IntrinsicPlans
open IntrinsicOwn (Reads HasSlot Published slot)
open GeneratorMeta (V key flag)
open Flow (Runs)
open Flow.ObjectEffect (normal lift normal_iff)
open Objects.Integrity (Ops ordinary)
variable {S : Type} {sys : Machine S} {h t u : Heap S} {i gl j : ObjectId}
  {k : Key} {v x : V} {p : IntrinsicIntegrity.Program} {subj : Subject}
  {api : API} {usage : Use} {ops : Ops S} {b : Bool}

def storeResult (gl : ObjectId) (k : Key) (api : API) (v : V) (b : Bool) : Code S Unit :=
  (query ordinary api v).bind fun x => seq (put gl k x) (equal gl k (flag b))

theorem store_iff (live : Live h v) (declared : HasSlot h gl k (slot .undef)) :
    Runs system (storeResult gl k api v b) h () t ↔
      api.exec ordinary h v = some (.normal (flag b),h) ∧
      Published h t gl k (flag b) ∧ Reads t gl k (flag b) := by
  rw [storeResult,Runs.bind_iff]
  constructor
  · rintro ⟨x,_,ran,rest⟩
    obtain ⟨seen,rfl⟩ := (query_iff live).mp ran
    obtain ⟨_,wrote,tested⟩ := seq_iff.mp rest
    obtain ⟨read,rfl⟩ := equal_iff.mp tested
    have pub := (put_iff declared).mp wrote
    cases (pub.ready.read refuse).deterministic (read refuse)
    exact ⟨seen,pub,read⟩
  · rintro ⟨seen,pub,read⟩
    exact ⟨_,_,(query_iff live).mpr ⟨seen,rfl⟩,
      seq_iff.mpr ⟨_,written pub,equal_iff.mpr ⟨read,rfl⟩⟩⟩

def viaAlias (gl : ObjectId) (k : Key) (api : API) (v : V) (b : Bool) : Code S Unit :=
  seq (ensure (decide (v = .object gl))) (seq (put gl k v)
    ((read gl k).bind fun x => checkFlag api x b))

theorem via_iff (live : Live h v) (declared : HasSlot h gl k (slot .undef)) :
    Runs system (viaAlias gl k api v b) h () t ↔
      v = .object gl ∧ Published h t gl k v ∧ Reads t gl k v ∧
        api.exec ordinary t v = some (.normal (flag b),t) := by
  rw [viaAlias,seq_iff]
  constructor
  · rintro ⟨_,yes,rest⟩
    obtain ⟨ok,rfl⟩ := ensure_iff.mp yes
    cases of_decide_eq_true ok
    obtain ⟨_,wrote,tail⟩ := seq_iff.mp rest
    have pub := (put_iff declared).mp wrote
    obtain ⟨_,_,got,last⟩ := Runs.bind_iff.mp tail
    obtain ⟨val,rfl⟩ := read_iff.mp got
    cases (pub.ready.read refuse).deterministic (val refuse)
    obtain ⟨seen,rfl⟩ := (flag_checked (v := .object gl)
      (still_open live declared pub) api b).mp last
    exact ⟨rfl,pub,val,seen⟩
  · rintro ⟨rfl,pub,got,seen⟩
    exact ⟨_,ensure_iff.mpr ⟨decide_eq_true rfl,rfl⟩,seq_iff.mpr ⟨_,written pub,Runs.bind_iff.mpr
      ⟨_,_,read_iff.mpr ⟨got,rfl⟩,(flag_checked (v := .object gl) (still_open live declared pub)
        api b).mpr ⟨seen,rfl⟩⟩⟩⟩

def follow (gl : ObjectId) (api : API) (v : V) : Use → Code S Unit
  | .truth neg => checkFlag api v (!neg)
  | .same b => checkFlag api v b
  | .alias name neg => viaAlias gl (key name) api v (!neg)
  | .store name b => storeResult gl (key name) api v b

def Post (gl : ObjectId) (v : V) (h t : Heap S) : Use → Prop
  | .truth _ | .same _ => h = t
  | .alias name _ => Published h t gl (key name) v
  | .store name b => Published h t gl (key name) (flag b)

theorem follow_iff (live : Live h v) (vars : Declared h gl usage) :
    Runs system (follow gl api v usage) h () t ↔ Ran h gl api v usage ∧ Post gl v h t usage := by
  constructor
  · intro run
    cases usage with
    | truth neg =>
      obtain ⟨got,eq⟩ := (flag_checked live api (!neg)).mp run
      exact ⟨.truth got,eq⟩
    | same b =>
      obtain ⟨got,eq⟩ := (flag_checked live api b).mp run
      exact ⟨.same got,eq⟩
    | alias name neg =>
      obtain ⟨eq,pub,read,got⟩ := (via_iff live (vars name rfl)).mp run
      exact ⟨.alias eq pub read got,pub⟩
    | store name b =>
      obtain ⟨got,pub,read⟩ := (store_iff live (vars name rfl)).mp run
      exact ⟨.store got pub read,pub⟩
  · rintro ⟨ran,post⟩
    cases ran with
    | truth got | same got => exact (flag_checked live _ _).mpr ⟨got,post⟩
    | alias eq pub read got =>
      have same := (pub.writes refuse).deterministic ((Published.writes post) refuse)
      cases same
      exact (via_iff live (vars _ rfl)).mpr ⟨eq,pub,read,got⟩
    | store got pub read =>
      cases (pub.writes refuse).deterministic ((Published.writes post) refuse)
      exact (store_iff live (vars _ rfl)).mpr ⟨got,pub,read⟩

theorem terminal (ran : Ran h gl api v usage) : ∃ t, Post gl v h t usage := by
  cases ran with
  | truth | same => exact ⟨h,rfl⟩
  | alias _ pub | store _ pub => exact ⟨_,pub⟩

end JsProof.Test262.IntrinsicIntegrityComposition
