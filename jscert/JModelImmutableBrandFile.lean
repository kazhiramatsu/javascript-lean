import JModelImmutableBrand

/-!
Replay all receiver references and retain the observation list. A
postcondition can inspect every receiver and reason in source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableBrandFile
open Test262 Test262.BufferBrand Objects.Buffers.Lock
open ImmutableBrand AsyncMachine
open Flow.Linear (Code effect)
variable {S : Type} {s t : S} {m : Method} {xs : List Origin} {os : List Observation}
  {p : BufferBrand.Program} {strict : Bool}

def walk (m : Method) : List Origin → Code S (List Observation)
  | [] => .done []
  | x :: tail =>
    (one m x).bind fun o => (walk m tail).bind fun rest => .done (o :: rest)

theorem walk_iff : Ends (walk m xs) s os t ↔ Attempts m xs os ∧ s = t := by
  induction xs generalizing os s t with
  | nil =>
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := AsyncMachine.unique (p := walk m []) (relation.mpr .done) h
      exact ⟨.nil,rfl⟩
    · rintro ⟨h,rfl⟩
      cases h
      exact relation.mpr .done
  | cons x xs ih =>
    rw [walk,AsyncMachine.bind]
    constructor
    · rintro ⟨o,u,head,tail⟩
      obtain ⟨step,rfl⟩ := observed.mp head
      obtain ⟨rest,v,steps,endRun⟩ := AsyncMachine.bind.mp tail
      obtain ⟨all,rfl⟩ := ih.mp steps
      obtain ⟨rfl,rfl⟩ := AsyncMachine.unique endRun (relation.mpr .done)
      exact ⟨.cons (reference ..) step all,rfl⟩
    · rintro ⟨runs,rfl⟩
      cases runs with
      | cons _ head tail =>
        exact ⟨_,_,observed.mpr ⟨head,rfl⟩,AsyncMachine.bind.mpr
          ⟨_,_,ih.mpr ⟨tail,rfl⟩,relation.mpr .done⟩⟩

def Seen (p : BufferBrand.Program) (os : List Observation) :=
  Ends (.action (fun h => extract h p.method) "method lookup")
    (initial p.method) callee (prepare p.method) ∧
  ((prepare p.method).role callee).callable = true ∧
  Ends (walk p.method p.group.attempts) (prepare p.method) os (prepare p.method)

theorem seen_iff : Seen p os ↔ BufferBrand.Runs strict p os := by
  rw [Seen,ImmutableMachine.action,walk_iff]
  exact ⟨fun ⟨a,b,c,_⟩ => ⟨a,b,c⟩,
    fun ok => ⟨ok.access,ok.callable,ok.steps,rfl⟩⟩

theorem every (h : Seen p os) (hooks : Hooks S) (s : S) :
    os.map Observation.origin = p.group.attempts ∧ os.length = p.group.attempts.length ∧
      ∀ o ∈ os, Reference p.method o.origin ∧ o.args = arguments p.method ∧
        Ends (dispatch hooks p.method (BufferBrand.lookup o.receiver)) s .typeError s := by
  have runs := (walk_iff.mp h.2.2).1
  refine ⟨runs.order.1,runs.order.2,?_⟩
  clear h
  generalize p.group.attempts = xs at runs
  induction runs with
  | nil => intro o no; cases no
  | cons _ head _ ih =>
    intro o inside
    cases inside with
    | head => exact ⟨reference ..,head.2.2.1,refuses head hooks s⟩
    | tail _ element => exact ih o element

theorem file {W Q R : Type} (sys : Flow.System W Q R) (w : W) {helper : Bool} {src : String} :
    BufferBrand.Verified helper strict src ↔ Accepted sys w BufferBrand.lex BufferBrand.parse
      strict src (fun p => p.helper = helper ∧ ∃ os, Seen p os) :=
  ImmutableMachine.source (run := BufferBrand.Runs strict)
    (pick := BufferBrand.Program.helper) seen_iff

end JsProof.JSCert.Registered.ImmutableBrandFile
