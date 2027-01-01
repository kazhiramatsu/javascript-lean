namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : List RegExpModifierParts.Slice × RegExpModifier.Program × List RegExpModifierParts.Delta :=
  regExpModifierPartsSnapshot% "Case0.body"
def part (n : Nat) := (proposal.1.drop n).headD ⟨"",0,0,[]⟩
def program := proposal.2.1
def updates := proposal.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl

theorem valid0 : (part 0).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid1 : (part 1).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid2 : (part 2).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid3 : (part 3).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid4 : (part 4).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid5 : (part 5).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid6 : (part 6).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid7 : (part 7).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid8 : (part 8).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid9 : (part 9).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid10 : (part 10).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid11 : (part 11).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid12 : (part 12).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid13 : (part 13).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid14 : (part 14).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
theorem valid15 : (part 15).Valid :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
def pieces := [part 0,part 1,part 2,part 3,part 4,part 5,part 6,part 7,part 8,part 9,part 10,part 11,part 12,part 13,part 14,part 15]
theorem covered : RegExpModifierParts.Covered 0 pieces := by
  refine .next (by kernel_rfl) valid0 ?_
  refine .next (by kernel_rfl) valid1 ?_
  refine .next (by kernel_rfl) valid2 ?_
  refine .next (by kernel_rfl) valid3 ?_
  refine .next (by kernel_rfl) valid4 ?_
  refine .next (by kernel_rfl) valid5 ?_
  refine .next (by kernel_rfl) valid6 ?_
  refine .next (by kernel_rfl) valid7 ?_
  refine .next (by kernel_rfl) valid8 ?_
  refine .next (by kernel_rfl) valid9 ?_
  refine .next (by kernel_rfl) valid10 ?_
  refine .next (by kernel_rfl) valid11 ?_
  refine .next (by kernel_rfl) valid12 ?_
  refine .next (by kernel_rfl) valid13 ?_
  refine .next (by kernel_rfl) valid14 ?_
  refine .next (by kernel_rfl) valid15 ?_
  exact .nil

theorem spelling : body = RegExpModifierParts.join (pieces.map RegExpModifierParts.Slice.text) := by kernel_rfl
theorem parsed : RegExpModifier.parse (RegExpModifierParts.tokens pieces) = some program := by kernel_rfl

theorem step0 : RegExpModifierParts.Step program updates 0 := by unfold RegExpModifierParts.Step; kernel_rfl
theorem step1 : RegExpModifierParts.Step program updates 1 := by unfold RegExpModifierParts.Step; kernel_rfl
theorem step2 : RegExpModifierParts.Step program updates 2 := by unfold RegExpModifierParts.Step; kernel_rfl
theorem step3 : RegExpModifierParts.Step program updates 3 := by unfold RegExpModifierParts.Step; kernel_rfl
theorem step4 : RegExpModifierParts.Step program updates 4 := by unfold RegExpModifierParts.Step; kernel_rfl
theorem step5 : RegExpModifierParts.Step program updates 5 := by unfold RegExpModifierParts.Step; kernel_rfl
theorem step6 : RegExpModifierParts.Step program updates 6 := by unfold RegExpModifierParts.Step; kernel_rfl
theorem step7 : RegExpModifierParts.Step program updates 7 := by unfold RegExpModifierParts.Step; kernel_rfl

theorem evaluated : RegExpModifier.check program = true := by
  apply RegExpModifierParts.checked (ds := updates)
  refine RegExpModifierParts.resume step0 ?_
  refine RegExpModifierParts.resume step1 ?_
  refine RegExpModifierParts.resume step2 ?_
  refine RegExpModifierParts.resume step3 ?_
  refine RegExpModifierParts.resume step4 ?_
  refine RegExpModifierParts.resume step5 ?_
  refine RegExpModifierParts.resume step6 ?_
  refine RegExpModifierParts.resume step7 ?_
  exact RegExpModifierParts.done (by kernel_rfl)

theorem proved : ∀ strict, RegExpModifierParts.Pass strict (script strict raw) :=
  fun strict => RegExpModifierParts.pass_parts (strict := strict) bind comment spelling covered parsed evaluated

theorem composed : ∀ strict, RegExpModifier.ModifierFlow.PartsPass strict (script strict raw) :=
  fun mode => RegExpModifier.ModifierFlow.parts_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
