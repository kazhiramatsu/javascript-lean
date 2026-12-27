import Test262SyncEvalParamsLookup

/-!
The result records exactly the boundary after parameter initialization. The generator cannot create a suspended iterator after a collision. An inner parser failure is unsupported, never an observed JavaScript exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams
open AsyncEvalParams.Inner (Declaration Name)

inductive Entry where
  | syntaxError | ordinaryBody | generatorBody
  deriving Repr, DecidableEq

def Target.ready : Target → Entry
  | .ordinary f => if f.generator then .generatorBody else .ordinaryBody
  | .arrow _ => .ordinaryBody

structure Activation where
  entry : Entry
  state : Store
  deriving Repr

def Target.call (t : Target) (d : Declaration) (g : Global) : Option Activation :=
  let s := t.start g
  match t.place d.name with
  | .isolated => none
  | .syntaxError => some ⟨.syntaxError,s⟩
  | .caller => some ⟨t.ready,(s.allocate d).capture t⟩

def Target.invoke (t : Target) (g : Global) : Option Activation := do
  t.call (← AsyncEvalParams.Inner.parse t.text) g

theorem Target.invoked {t : Target} {g : Global} {out : Activation}
    (h : t.invoke g = some out) :
    ∃ d, AsyncEvalParams.Inner.Parsed t.text d ∧ t.call d g = some out := by
  unfold invoke at h
  obtain ⟨d,p,r⟩ := AsyncEdge.bind_some h
  exact ⟨d,AsyncEvalParams.Inner.parsed p,r⟩

theorem Target.skipped (t : Target) (d : Declaration) (g : Global)
    (conflict : ScopeEval.Clash d.name.spelling t.interval) :
    t.call d g = some ⟨.syntaxError,t.start g⟩ := by
  rw [call,(conflict_iff ..).mpr conflict]

theorem Target.error_iff (t : Target) (d : Declaration) (g : Global) (s : Store) :
    t.call d g = some ⟨.syntaxError,s⟩ ↔
    ScopeEval.Clash d.name.spelling t.interval ∧ s = t.start g := by
  rw [← conflict_iff,call]
  cases t.place d.name with
  | isolated => constructor <;> first | rintro ⟨bad,_⟩; cases bad | intro h; cases h
  | syntaxError =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩; rfl
  | caller =>
    have ok : t.ready ≠ .syntaxError := by
      cases t with
      | arrow _ => intro h; cases h
      | ordinary f =>
        obtain ⟨_,gen,_,_,_⟩ := f
        cases gen <;> intro h <;> cases h
    constructor
    · intro h; exact False.elim (ok (congrArg Activation.entry (Option.some.inj h)))
    · rintro ⟨bad,_⟩; cases bad

theorem ordinary_blocked (f : AsyncEvalParams.Function) (rhs : Option Text) (g : Global) :
    (Target.ordinary f).call ⟨.arguments,rhs⟩ g = some ⟨.syntaxError,(Target.ordinary f).start g⟩ := by
  rw [Target.call,ordinary_arguments]

theorem arrow_started (a : Arrow) (rhs : Option Text) (g : Global)
    (absent : a.position = .absent) :
    (Target.arrow a).call ⟨.arguments,rhs⟩ g =
      some ⟨.ordinaryBody,scope g (Cell.initialize rhs) a.captures⟩ := by
  rcases a with ⟨pos,text,save⟩
  cases absent
  cases save <;> rfl

theorem arrow_blocked (a : Arrow) (rhs : Option Text) (g : Global)
    (present : a.position ≠ .absent) :
    (Target.arrow a).call ⟨.arguments,rhs⟩ g =
      some ⟨.syntaxError,(Target.arrow a).start g⟩ := by
  rcases a with ⟨pos,text,save⟩
  cases pos <;> cases save <;> first | rfl | exact False.elim (present rfl)

theorem activation_global {t : Target} {d : Declaration} {g : Global} {out : Activation}
    (eq : t.call d g = some out) : out.state.global = g := by
  rw [Target.call] at eq
  cases h : t.place d.name <;> rw [h] at eq
  case isolated => cases eq
  case syntaxError => cases eq; rfl
  case caller =>
    cases eq
    unfold Store.capture
    cases t with
    | ordinary f => unfold Store.allocate; cases (d.name == Name.arguments) <;> rfl
    | arrow a =>
      unfold Store.allocate
      obtain ⟨_,_,s⟩ := a
      cases s <;> cases (d.name == Name.arguments) <;> rfl

end JsProof.Test262.SyncEvalParams
