import Test262ArrayShadowShrink

/-! A throw assertion opens a local function environment. Unsupported
evaluation cannot witness a throw. Stop at the first actual TypeError,
preserving mutations but removing local declarations on return. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ArrayShadow
open Objects
open DescriptorScripts (Store guard_then)

def reserve (h : Store) : Command → Store
  | .declare x _ => DescriptorScripts.reserve h x
  | .act _ => h

def enter (h : Store) (cs : List Command) : Store := cs.foldl reserve h

def leave (h t : Store) : Store :=
  { t with extra := { t.extra with locals := h.extra.locals } }

def first (strict : Bool) (h : Store) : List Command → Option Store
  | [] => none
  | c::cs => do
    let (answer,t) ← dispatch strict h c
    guard (!t.extra.invalid)
    match answer with
    | .normal _ => first strict t cs
    | .typeError => return t
    | .throwValue _ => none

inductive First (strict : Bool) : Store → List Command → Store → Prop where
  | stop {h t c cs} : Does strict h c (.typeError,t) → t.extra.invalid = false →
      First strict h (c::cs) t
  | next {h s t c cs v} : Does strict h c (.normal v,s) → s.extra.invalid = false →
      First strict s cs t → First strict h (c::cs) t

variable {strict : Bool} {h s t : Store} {cs : List Command}

theorem first_iff : first strict h cs = some t ↔ First strict h cs t := by
  induction cs generalizing h with
  | nil => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩
  | cons c cs ih =>
    rw [first]
    constructor
    · intro yes
      obtain ⟨⟨r,u⟩,ran,ok⟩ := Assign.bind_some_iff.mp yes
      obtain ⟨valid,rest⟩ := guard_then.mp ok
      have good := (Bool.not_eq_true' _).mp valid
      cases r with
      | normal x => exact .next (dispatch_iff.mp ran) good (ih.mp rest)
      | typeError => cases rest;exact .stop (dispatch_iff.mp ran) good
      | throwValue => cases rest
    · intro yes
      cases yes with
      | stop step good =>
        rw [dispatch_iff.mpr step]
        exact guard_then.mpr ⟨(Bool.not_eq_true' _).mpr good,rfl⟩
      | next step good tail =>
        rw [dispatch_iff.mpr step]
        exact guard_then.mpr ⟨(Bool.not_eq_true' _).mpr good,ih.mpr tail⟩

def callback (strict : Bool) (h : Store) (cs : List Command) : Option Store :=
  (first strict (enter h cs) cs).map (leave h)

theorem callback_iff : callback strict h cs = some t ↔
    ∃ u, First strict (enter h cs) cs u ∧ leave h u = t := by
  unfold callback
  constructor
  · intro ok
    cases run : first strict (enter h cs) cs with
    | none => rw [run] at ok;cases ok
    | some u =>
      rw [run] at ok
      exact ⟨u,first_iff.mp run,Option.some.inj ok⟩
  · rintro ⟨u,ran,rfl⟩
    rw [first_iff.mpr ran];rfl

theorem restored (ok : callback strict h cs = some t) :
    t.extra.locals = h.extra.locals ∧
      ∃ u, First strict (enter h cs) cs u ∧ t.nodes = u.nodes := by
  obtain ⟨u,ran,rfl⟩ := callback_iff.mp ok
  exact ⟨rfl,u,ran,rfl⟩

end JsProof.Test262.ArrayShadow
