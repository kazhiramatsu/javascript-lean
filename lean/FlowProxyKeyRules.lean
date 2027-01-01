import FlowProxyTarget
/-!
The independent ordinary-target checker uses a single descriptor snapshot.
The proxy interpreter instead issues individual queries, as required for
an exotic target. They coincide on an ordinary target, in the state after
creating the complete result list, including getters on that list.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Proxy
open Objects (Object)
open Objects.Proxies (honorsKeys honorsKeys_iff omittable)

theorem included (xs ys : List Key) :
    xs.all (fun key => decide (key ∈ ys)) = true ↔ ∀ k, k ∈ xs → k ∈ ys := by
  induction xs with
  | nil => exact ⟨fun _ _ bad => (by cases bad),fun _ => rfl⟩
  | cons a rest ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨first,more⟩ k mem
      cases mem with
      | head => exact first
      | tail _ later => exact more k later
    · intro all
      exact ⟨all _ (.head _),fun k mem => all k (.tail _ mem)⟩

theorem accepts_iff (o : Object) (ks : List Key) :
    (ks.Nodup ∧ accepts o.extensible ks o.ownKeys (fixed o o.ownKeys) = true) ↔
      honorsKeys o ks = true := by
  rw [honorsKeys_iff,accepts,Bool.and_eq_true,Bool.or_eq_true,
    Bool.and_eq_true,included,included,included]
  constructor
  · rintro ⟨different,frozen,all⟩
    refine ⟨different,?_,?_⟩
    · intro k present
      rcases all with extensible | exactKeys
      · have held := (o.mem_ownKeys k).mp present
        cases read : o.own k with
        | none => rw [read] at held; cases held
        | some d =>
          cases cfg : d.configurable with
          | false =>
            right
            apply frozen k
            apply List.mem_filter.mpr
            refine ⟨present,?_⟩
            rw [read,Option.any_some,cfg]
            rfl
          | true =>
            left
            rw [omittable,extensible,read,Option.any_some,cfg]
            rfl
      · exact .inr (exactKeys.1 k present)
    · intro k present
      exact all.elim Or.inl (fun exactKeys => Or.inr (exactKeys.2 k present))
  · rintro ⟨different,keep,back⟩
    refine ⟨different,?_,?_⟩
    · intro k frozen
      obtain ⟨present,locked⟩ := List.mem_filter.mp frozen
      rcases keep k present with optional | listed
      · unfold omittable at optional
        cases eq : o.own k with
        | none => rw [eq] at locked; cases locked
        | some d =>
          rw [eq,Option.any_some] at locked
          rw [eq,Option.any_some,Bool.and_eq_true] at optional
          rw [optional.2] at locked
          cases locked
      · exact listed
    · cases eq : o.extensible with
      | true => exact .inl rfl
      | false =>
        right
        constructor
        · intro k present
          rcases keep k present with optional | listed
          · rw [omittable,eq] at optional; cases optional
          · exact listed
        · intro k present
          rcases back k present with flex | listed
          · rw [eq] at flex; cases flex
          · exact listed

variable {sys : Machine} {m : Module} {s t u v : World} {out : Exit (List Key)}
  {i f handler target n : Nat} {o : Object} {ks : List Key} {result : Val}

theorem bind_ok {A B : Type} {x : B} {p : Action A} {next : A → Action B}
    (ran : Runs sys (Act.bind p next) s (.ok x) t) :
    ∃ a u, Runs sys p s (.ok a) u ∧ Runs sys (next a) u (.ok x) t := by
  obtain ⟨exit,u,first,rest⟩ := Runs.bind_iff.mp ran
  cases exit with
  | error e => cases rest
  | ok a => exact ⟨a,u,first,rest⟩

theorem reported_unique (ran : Runs sys (reported m result) s (.ok ks) t) :
    ks.Nodup := by
  cases result with
  | primitive | symbol => rw [reported.eq_def] at ran; cases ran
  | object arr =>
    rw [reported] at ran
    obtain ⟨_,_,_,read⟩ := bind_ok ran
    obtain ⟨_,_,_,walk⟩ := bind_ok read
    obtain ⟨xs,_,_,last⟩ := bind_ok walk
    rw [validated] at last
    split at last
    · rename_i good
      cases last
      exact of_decide_eq_true good
    · cases last

theorem checked_keys {s' : World} (path : Runs sys (route m (key "ownKeys") (i+1) i)
      s (.ok (.trap f handler target)) u)
    (called : Runs sys (trap f handler target []) u (.ok result) v)
    (converted : Runs sys (reported m result) v (.ok ks) t)
    (base : Target m t.heap target o) :
    Runs sys (keysFrom m (n+2) i) s out s' ↔
      Runs sys (validated (honorsKeys o ks) ks) t out s' := by
  rw [keysFrom,through,after_ok path]
  dsimp only
  rw [after_ok called,after_ok converted,after_ok base.flexible,
    after_ok (base.keys n),after_ok (base.required o.ownKeys)]
  have same : accepts o.extensible ks o.ownKeys (fixed o o.ownKeys) = honorsKeys o ks := by
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun ok => (accepts_iff o ks).mp ⟨reported_unique converted,ok⟩,
      fun ok => ((accepts_iff o ks).mpr ok).2⟩
  rw [same]

end JsProof.Flow.Proxy
