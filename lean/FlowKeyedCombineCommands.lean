import FlowKeyedCombineOverrides

/-!
The budget is consumed only inside combination expressions. Each
command has its own sequencing boundary and carries the complete state
forward, including the modified prototype and lexical environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedCombineComposition
open Values Objects Flow.Linear KeyedCombine
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedCombine.State} {i j : ObjectId} {v : V} {n : Native}
  {c : Call} {e : KeyedCombine.Expr} {fuel : Nat} {cmd : Cmd}
  {xs ys : List Cmd} {p : KeyedCombine.Program} {strict helpers : Bool}


def assertBool (q : KeyedCombine.State → Query.Op Bool) (expected : Bool) : Plan Unit :=
  (observe q).bind fun seen => insist (decide (seen = expected)) (.done ())

theorem assert_eq (q : KeyedCombine.State → Query.Op Bool) (expected : Bool)
    (s : KeyedCombine.State) :
    store (assertBool q expected) s = (do
      let yes ← Query.eval (q s)
      guard (decide (yes = expected))
      return s) := by
  rw [assertBool,store_bind,observe_eq]
  cases Query.eval (q s) with
  | none => rfl
  | some b =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_test];rfl

def command (fuel : Nat) : Cmd → Plan Unit
  | .bind b x e => .read fun s =>
    Flow.Linear.require (writable s b x = true) <|
    (value fuel e).bind fun v => modify fun t => KeyedTable.assign t b x v
  | .same a expected =>
    (value fuel a).bind fun v =>
      Flow.Linear.require (decide (v = .primitive expected) = true) (.done ())
  | .identity x y expected => assertBool (fun s => same s x y) expected
  | .belongs x derived expected => assertBool (fun s => member s x derived) expected
  | .compare a expected => comparePlan fuel a expected
  | .cls which => derive which
  | .patch => patch
  | .restore => restore
  | .leave => modify leave

theorem command_eq (cmd : Cmd) (s : KeyedCombine.State) :
    store (command 132 cmd) s = run s cmd := by
  cases cmd with
  | bind =>
    rw [command,store_read,store_require,run]
    apply continue_eq;intro _
    apply store_on (value_eq ..)
    intro v t;rfl
  | same =>
    rw [command,run]
    apply store_on (value_eq ..)
    intro v t
    dsimp only
    rw [store_require];rfl
  | identity => rw [command,assert_eq,same_eq,run]
  | belongs => rw [command,assert_eq,member_eq,run]
  | compare => exact compare_eq ..
  | cls => exact derive_eq ..
  | patch => exact patch_eq ..
  | restore => exact restore_eq ..
  | leave => rfl

theorem bind_iff {b : KeyedTable.Binding} {x : String} :
    Trace (command fuel (.bind b x e)) s () t ↔
      writable s b x = true ∧ ∃ v u, Trace (value fuel e) s v u ∧
        t = KeyedTable.assign u b x v := by
  rw [command,Trace,store_trace,store_read,← store_trace]
  change Trace _ s () t ↔ _
  rw [KeyedSchedule.checked,KeyedSchedule.joined]
  apply and_congr_right;intro _
  apply exists_congr;intro _
  apply exists_congr;intro _
  apply and_congr_right;intro _
  rw [Trace,store_trace,modify_eq,Option.some.injEq,eq_comm]

theorem same_iff {d : Datum} :
    Trace (command fuel (.same e d)) s () t ↔ Trace (value fuel e) s (.primitive d) t := by
  rw [command,KeyedSchedule.joined]
  constructor
  · rintro ⟨v,u,ran,ok⟩
    obtain ⟨eq,done⟩ := KeyedSchedule.checked.mp ok
    cases of_decide_eq_true eq
    cases (KeyedSchedule.finish.mp done).2
    exact ran
  · intro ran
    exact ⟨_,_,ran,KeyedSchedule.checked.mpr
      ⟨decide_eq_true rfl,KeyedSchedule.finish.mpr ⟨rfl,rfl⟩⟩⟩

theorem command_sound (ran : Trace (command fuel cmd) s () t) : Step s t cmd := by
  cases cmd with
  | bind =>
    obtain ⟨free,v,u,first,eq⟩ := bind_iff.mp ran
    exact ⟨free,v,u,value_sound first,eq⟩
  | same => exact value_sound (same_iff.mp ran)
  | compare => exact compare_sound ran
  | _ => exact step_sound (by rw [← command_eq];exact store_trace.mp ran)

theorem independent (ok : run s cmd = some t) (stable : ∀ f, command f cmd = command 132 cmd) :
    Enough fun f => Trace (command f cmd) s () t :=
  ⟨0,fun f _ => store_trace.mpr (by rw [stable f,command_eq];exact ok)⟩

theorem command_complete (ok : Step s t cmd) :
    Enough fun f => Trace (command f cmd) s () t := by
  cases cmd with
  | bind =>
    obtain ⟨free,v,u,first,eq⟩ := ok
    exact (value_complete first).map fun _ ran => bind_iff.mpr ⟨free,v,u,ran,eq⟩
  | same => exact (value_complete ok).map fun _ ran => same_iff.mpr ran
  | compare => exact compare_complete ok
  | identity =>
    obtain ⟨seen,rfl⟩ := ok
    apply independent _ (fun _ => rfl)
    exact GeneratorMeta.repack (identical_iff.mpr seen)
      (GeneratorMeta.repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl)
  | belongs =>
    obtain ⟨seen,rfl⟩ := ok
    apply independent _ (fun _ => rfl)
    exact GeneratorMeta.repack (membership_iff.mpr seen)
      (GeneratorMeta.repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl)
  | cls => exact independent (derived_iff.mpr ok) (fun _ => rfl)
  | patch => exact independent (patch_iff.mpr ok) (fun _ => rfl)
  | restore => exact independent (restore_iff.mpr ok) (fun _ => rfl)
  | leave => exact independent (congrArg some (Eq.symm ok)) (fun _ => rfl)

end JsProof.Test262.KeyedCombineComposition
