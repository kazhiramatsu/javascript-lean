import FlowLexicalSwitchRun

/-!
The script restores the parent. Separate reads and writes probe the
inner binding before selection and after evaluation. Every poststore is
explicit, so a successful mutable write cannot pass as an unchanged cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LexicalSwitchComposition
open Flow.Linear
open GeneratorMeta (V)
open AnnexEvalComposition (Trace)
open LexicalInit (Chain Site Store)
open LexicalInitComposition (reserve resolve install access)
open LexicalSwitch (Decl selected entered after)
variable {p : LexicalSwitch.Program} {i : Site} {parent : Chain} {s t : Store}
  {r : TryFlow.Result V}


def afterWrite (p : LexicalSwitch.Program) (i : Site) (post : Store) (v : V) :
    LexicalInit.Outcome :=
  if entered p then
    if p.decl.fixed then (.error (.immutable i),post)
    else (.ok v,LexicalInit.initialized i false v post)
  else (.error (.temporal i),post)

theorem write_iff {strict : Bool} {v : V} :
    let post := after p i s
    let expected := afterWrite p i post v
    Trace (access strict (p.scope i parent) (.write v)) post expected.1 expected.2 ↔
    LexicalInit.access strict (p.scope i parent) (.write v) post =
      if entered p then
        if p.decl.fixed then some (.error (.immutable i),post)
        else some (.ok v,LexicalInit.initialized i false v post)
      else some (.error (.temporal i),post) := by
  dsimp only
  rw [LexicalInitComposition.access_iff]
  unfold afterWrite
  cases entered p <;> cases p.decl.fixed <;> rfl

def carry (p : LexicalSwitch.Program) (i : Site) (parent : Chain) (prior : V) :=
  (run p i parent).bind fun out => .done (out.outcome.fill prior)

theorem carry_iff {prior : V} :
    (∃ t, Trace (carry p i parent prior) s r t) ↔
    (LexicalSwitch.run p i parent s).map (fun out => out.outcome.fill prior) = some r := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨out,mid,hit,done⟩ := AnnexEvalComposition.bind_iff.mp h
    obtain ⟨rfl,_⟩ := AnnexEvalComposition.done_iff.mp done
    rw [(run_iff.mp hit).1]; rfl
  · intro h
    cases eq : LexicalSwitch.run p i parent s with
    | none => rw [eq] at h; cases h
    | some out =>
      rw [eq,Option.map_some,Option.some.injEq] at h
      exact ⟨_,AnnexEvalComposition.bind_iff.mpr
        ⟨out,_,run_iff.mpr ⟨eq,rfl⟩,AnnexEvalComposition.done_iff.mpr ⟨h,rfl⟩⟩⟩

structure Scenario (p : LexicalSwitch.Program) (i : Site) (parent : Chain) (s : Store) : Prop where
  selection : Trace (clauses p i parent) (p.start i s) (.normal (some .undef)) (after p i s)
  restored : Trace (run p i parent) s ⟨parent,after p i s,.normal (some .undef)⟩ (after p i s)
  hidden : ∀ j, i ≠ j → LexicalInit.lookup j (after p i s) = LexicalInit.lookup j s
  temporal : ∀ strict op, Trace (access strict (p.scope i parent) op) (p.start i s)
    (.error (.temporal i)) (p.start i s)
  value : ∀ strict, Trace (access strict (p.scope i parent) .read) (after p i s)
    (if entered p then .ok p.decl.value else .error (.temporal i)) (after p i s)
  update : ∀ strict x, let post := after p i s
    let expected := afterWrite p i post x
    Trace (access strict (p.scope i parent) (.write x)) post expected.1 expected.2
  valueSlot : ∀ prior, ∃ t, Trace (carry p i parent prior) s (.normal (some .undef)) t

theorem scenario_iff : Scenario p i parent s ↔ LexicalSwitch.Scenario p i parent s := by
  constructor
  · intro h
    exact ⟨clauses_iff.mp h.selection,(run_iff.mp h.restored).1,h.hidden,
      fun mode op => LexicalInitComposition.access_iff.mp (h.temporal mode op),
      fun mode => LexicalInitComposition.access_iff.mp (h.value mode),
      fun mode v => write_iff.mp (h.update mode v),fun prior => carry_iff.mp (h.valueSlot prior)⟩
  · intro h
    exact ⟨clauses_iff.mpr h.selectedBody,run_iff.mpr ⟨h.restored,rfl⟩,h.hidden,
      fun mode op => LexicalInitComposition.access_iff.mpr (h.temporal mode op),
      fun mode => LexicalInitComposition.access_iff.mpr (h.value mode),
      fun mode v => write_iff.mpr (h.update mode v),fun prior => carry_iff.mpr (h.valueSlot prior)⟩

end JsProof.Test262.LexicalSwitchComposition
