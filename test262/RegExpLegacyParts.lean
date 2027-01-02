namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : List RegExpModifierParts.Slice × RegExpLegacyMatch.Program × List RegExpLegacyParts.Delta :=
  regExpLegacyPartsSnapshot% "Case0.body"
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
theorem parsed : RegExpLegacyParts.parse (RegExpModifierParts.tokens pieces) = some program := by kernel_rfl

theorem step0 : RegExpLegacyParts.Step program updates 0 := by
  unfold RegExpLegacyParts.Step
  kernel_rfl
theorem step1 : RegExpLegacyParts.Step program updates 1 := by
  unfold RegExpLegacyParts.Step
  kernel_rfl
theorem step2 : RegExpLegacyParts.Step program updates 2 := by
  unfold RegExpLegacyParts.Step
  kernel_rfl
theorem step3 : RegExpLegacyParts.Step program updates 3 := by
  unfold RegExpLegacyParts.Step
  kernel_rfl
theorem step4 : RegExpLegacyParts.Step program updates 4 := by
  unfold RegExpLegacyParts.Step
  kernel_rfl
theorem step5 : RegExpLegacyParts.Step program updates 5 := by
  unfold RegExpLegacyParts.Step
  kernel_rfl
theorem step6 : RegExpLegacyParts.Step program updates 6 := by
  unfold RegExpLegacyParts.Step
  kernel_rfl
theorem step7 : RegExpLegacyParts.Step program updates 7 := by
  unfold RegExpLegacyParts.Step
  kernel_rfl
theorem step8 : RegExpLegacyParts.Step program updates 8 := by
  unfold RegExpLegacyParts.Step
  kernel_rfl
theorem step9 : RegExpLegacyParts.Step program updates 9 := by
  unfold RegExpLegacyParts.Step
  kernel_rfl
theorem step10 : RegExpLegacyParts.Step program updates 10 := by
  unfold RegExpLegacyParts.Step
  kernel_rfl
theorem step11 : RegExpLegacyParts.Step program updates 11 := by
  unfold RegExpLegacyParts.Step
  kernel_rfl

theorem evaluated : RegExpLegacyParts.check program = true := by
  apply RegExpLegacyParts.checked (ds := updates)
  refine RegExpLegacyParts.resume step0 ?_
  refine RegExpLegacyParts.resume step1 ?_
  refine RegExpLegacyParts.resume step2 ?_
  refine RegExpLegacyParts.resume step3 ?_
  refine RegExpLegacyParts.resume step4 ?_
  refine RegExpLegacyParts.resume step5 ?_
  refine RegExpLegacyParts.resume step6 ?_
  refine RegExpLegacyParts.resume step7 ?_
  refine RegExpLegacyParts.resume step8 ?_
  refine RegExpLegacyParts.resume step9 ?_
  refine RegExpLegacyParts.resume step10 ?_
  refine RegExpLegacyParts.resume step11 ?_
  unfold RegExpLegacyParts.Pending
  kernel_rfl

theorem proved : ∀ strict, RegExpLegacyParts.Pass strict (script strict raw) :=
  fun strict => RegExpLegacyParts.pass_parts (strict := strict) bind comment spelling covered parsed evaluated

theorem composed : ∀ strict, RegExpLegacyMatch.FrameFlow.PartsPass strict (script strict raw) :=
  fun mode => RegExpLegacyMatch.FrameFlow.parts_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
