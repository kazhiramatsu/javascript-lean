import Test262LetLineAct

/-!
Inspect the final object itself, including absence of let and all three global property attributes. There is no projected answer without a successful Script completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LetLine
open GeneratorMeta (V num key unpack repack)
open AssignmentVariable (absent initial global)

abbrev Snapshot := V × Option Objects.Descriptor × Option Objects.Descriptor

def snapshot (v : V) (o : Objects.Object) : Snapshot :=
  (v,o.own (key "x"),o.own (key "let"))

def expected : Program → Snapshot
  | ⟨false,.write n⟩ => (num n,some (.fresh (num n)),none)
  | _ => (.undef,none,none)

def collect (p : Program) : Option Snapshot := do
  let (.normal (some x),h) ← p.act initial | none
  let o ← h.node global
  pure (snapshot x o)

def check (p : Program) : Bool :=
  absent "let" && (absent "x" && decide (collect p = some (expected p)))

def Observed (p : Program) : Prop :=
  absent "let" = true ∧ absent "x" = true ∧
  ∃ x h o, p.act initial = some (.normal (some x),h) ∧ h.node global = some o ∧
    snapshot x o = expected p

theorem collect_iff {p z} :
    collect p = some z ↔
    ∃ x h o, p.act initial = some (.normal (some x),h) ∧ h.node global = some o ∧
      snapshot x o = z := by
  constructor
  · intro hit
    obtain ⟨⟨r,h⟩,ran,hit⟩ := unpack hit
    cases r with
    | normal slot =>
      cases slot with
      | none => cases hit
      | some x =>
        obtain ⟨o,found,eq⟩ := unpack hit
        exact ⟨x,h,o,ran,found,Option.some.inj eq⟩
    | _ => cases hit
  · rintro ⟨x,h,o,ran,found,rfl⟩
    exact repack ran (repack found rfl)

theorem check_iff {p} : check p = true ↔ Observed p := by
  unfold check Observed
  rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,collect_iff]

theorem reached {n} (ok : Observed ⟨false,.write n⟩) :
    ∃ h o, Objects.Assignment.Executes (assign (num n)) initial (.normal (num n),h) ∧
      h.node global = some o ∧ o.own (key "x") = some (.data (num n) true true true) ∧
      o.own (key "let") = none := by
  obtain ⟨_,_,x,h,o,ran,found,eq⟩ := ok
  have info := Prod.mk.inj eq
  obtain ⟨val,both⟩ := info
  obtain ⟨left,right⟩ := Prod.mk.inj both
  change x = num n at val
  subst x
  exact ⟨_,_,outside_write.mp ran,found,left,right⟩

theorem ignored {part} (ok : Observed ⟨true,part⟩) :
    ∃ o, initial.node global = some o ∧ o.own (key "x") = none ∧ o.own (key "let") = none := by
  obtain ⟨_,_,x,h,o,ran,found,eq⟩ := ok
  rw [inside] at ran
  cases ran
  exact ⟨_,found,Prod.mk.inj (Prod.mk.inj eq).2⟩

end JsProof.Test262.LetLine
