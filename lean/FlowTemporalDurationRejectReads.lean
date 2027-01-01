import FlowTemporalDurationRejectProjection

/-!
Do not supply any field list to the conversion. Execute one Get at a time
followed by its conversion. The list reconstructed by the plan describes
the complete ordered Access and agrees with every relational witness on
all the keys observed by the operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRejectComposition
open Objects Objects.Temporal TemporalDurationReject
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z m : World S} {r : Realm} {e : TypeErrorInfo}
  {i j fn : ObjectId} {strict : Bool} {f : Fault} {c : TemporalDurationReject.Call}
  {xs ys : Fields} {ks : List Part} {k : Part} {x : V} {v : Option Scalar} {d : Duration}
  {a : Shape} {arg : Argument} {opt : Option Text} {p : TemporalDurationReject.Program}

open TemporalDurationReject (get)

def fields (j : ObjectId) : List Part → Code S Fields
  | [] => .done []
  | k :: rest => (inspect j k).bind fun v =>
    (fields j rest).bind fun xs => .done (put k v xs)

theorem sparse (ran : Runs sys (fields j ks) w xs t) :
    ∀ k, k ∉ ks → get k xs = none := by
  induction ks generalizing w xs t with
  | nil => rw [fields] at ran; cases ran; exact fun _ _ => rfl
  | cons k rest ih =>
    rw [fields,Runs.bind_iff] at ran
    obtain ⟨_,_,_,more⟩ := ran
    obtain ⟨_,_,step,done⟩ := Runs.bind_iff.mp more
    cases done
    intro p miss
    have ne : p ≠ k := by intro eq; cases eq; exact miss (.head _)
    rw [put_other ne]
    exact ih step p (fun h => miss (.tail _ h))

theorem access_of_fields (different : ks.Nodup) (ran : Runs sys (fields j ks) w xs t) :
    Access w j xs ks ∧ w = t := by
  induction ks generalizing xs t with
  | nil => rw [fields] at ran; cases ran; exact ⟨.done,rfl⟩
  | cons k rest ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp different
    rw [fields,Runs.bind_iff] at ran
    obtain ⟨v,_,entry,more⟩ := ran
    obtain ⟨read,converted,rfl⟩ := inspect_iff.mp entry
    obtain ⟨ys,_,tail,done⟩ := Runs.bind_iff.mp more
    cases done
    obtain ⟨facts,rfl⟩ := ih nodup tail
    have same : get k (put k v ys) = v := put_own (sparse tail k fresh)
    refine ⟨.more (same.symm ▸ read) (same.symm ▸ converted)
      (access_transfer facts ?_),rfl⟩
    intro p mem
    exact (put_other (fun (eq : p = k) => fresh (eq ▸ mem))).symm

theorem fields_of_access (sys : Machine S) (different : ks.Nodup) (old : Access w j xs ks) :
    ∃ ys, Runs sys (fields j ks) w ys w ∧ Agree ks xs ys := by
  induction old with
  | done => exact ⟨[],.done,fun _ bad => by cases bad⟩
  | @more k ks read converted _ ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp different
    obtain ⟨ys,run,eq⟩ := ih nodup
    exact ⟨_,Runs.bind (inspect_iff.mpr ⟨read,converted,rfl⟩)
      (Runs.bind run .done),extend_agree (sparse run k fresh) eq fresh⟩

theorem reads_agree (different : ks.Nodup)
    (first : Access w j xs ks) (second : Access w j ys ks) : Agree ks xs ys := by
  obtain ⟨_,left,a⟩ := fields_of_access TemporalWorld.system different first
  obtain ⟨_,right,b⟩ := fields_of_access TemporalWorld.system different second
  cases (TemporalWorld.deterministic left right).1
  exact fun k mem => (a k mem).trans (b k mem).symm

end JsProof.Test262.TemporalDurationRejectComposition
