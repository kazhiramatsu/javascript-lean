import Test262SmStrictPrologueControls

/-!
Both Script variants run every helper call. Only the dedicated non-strict profile can retain a raw legacy token in the outer declaration. The constructor call is the final nonempty completion of that Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictPrologue
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open SmStrictLegacy (Sequence Atom Admissible Decoded decoded_iff)

open GeneratorMeta (V)

def check (strict : Bool) (p : Program) :=
  p.probes.all (rejects strict) &&
    match p.controls with
    | none => true
    | some c => !strict && controls c

def finishValue (p : Program) : V :=
  match p.controls with
  | none => .undef
  | some _ => .object produced.1

def Done (strict : Bool) (p : Program) (v : V) :=
  (∃ t, Series strict p.probes HarnessSelf.initial t) ∧
    match p.controls with
    | none => v = .undef
    | some c => strict = false ∧ Successful c ∧ v = .object produced.1

theorem done_iff {strict p} : check strict p = true ↔ Done strict p (finishValue p) := by
  rw [check,Bool.and_eq_true,series_iff SmCaught.initial,Done,finishValue]
  apply and_congr_right
  intro _
  cases p.controls with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some c =>
    change (!strict && controls c) = true ↔ strict = false ∧ Successful c ∧ _
    rw [Bool.and_eq_true,Bool.not_eq_true',successful_iff]
    exact ⟨fun h => ⟨h.1,h.2,rfl⟩, fun h => ⟨h.1,h.2.1⟩⟩

theorem Done.count {strict p v} (ok : Done strict p v) :
    ∃ t, Series strict p.probes HarnessSelf.initial t ∧
      t.nodes.length = HarnessSelf.initial.nodes.length + p.probes.length ∧
      t.extra = HarnessSelf.initial.extra := by
  obtain ⟨t,run⟩ := ok.1
  exact ⟨t,run,run.state.state.1,run.state.state.2.1⟩

def approved (sloppy : Bool) (p : Program) :=
  (p.controls.isSome == sloppy) && check false p && (sloppy || check true p)

def Allowed (sloppy strict : Bool) := sloppy = false ∨ strict = false

theorem approved_iff {sloppy p} : approved sloppy p = true ↔
    p.controls.isSome = sloppy ∧ ∀ strict, Allowed sloppy strict → Done strict p (finishValue p) := by
  rw [approved,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    ← Option.some.injEq,SmStrictSyntax.bool_iff,done_iff,done_iff]
  constructor
  · rintro ⟨⟨matchMode,a⟩,either⟩
    refine ⟨matchMode,?_⟩
    rintro (_|_) allowed
    · exact a
    · rcases allowed with e|e
      · exact either.resolve_left (fun h => Bool.noConfusion (h.symm.trans e))
      · cases e
  · rintro ⟨e,run⟩
    refine ⟨⟨e,run false (.inr rfl)⟩,?_⟩
    cases sloppy with
    | false => exact .inr (run true (.inl rfl))
    | true => exact .inl rfl

def Pass (sloppy strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
    p.controls.isSome = sloppy ∧ Allowed sloppy strict ∧ Done strict p (finishValue p)

theorem verified {sloppy raw header body} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved sloppy p = true) (strict : Bool) (permitted : Allowed sloppy strict) :
    Pass sloppy strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(approved_iff.mp ok).1,
    permitted,(approved_iff.mp ok).2 strict permitted⟩

theorem Pass.replay (ok : Pass sloppy strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
      p.controls.isSome = sloppy ∧ Allowed sloppy strict ∧ check strict p = true := by
  obtain ⟨ts,p,spelling,read,mode,permitted,checked⟩ := ok
  exact ⟨ts,p,spelling,read,mode,permitted,done_iff.mpr checked⟩

end JsProof.Test262.SmStrictPrologue
