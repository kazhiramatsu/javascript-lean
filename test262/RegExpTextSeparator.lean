namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : List RegExpModifierParts.Slice × RegExpTextSeparator.Program × List WorldReplay.Delta :=
  regExpTextSeparatorSnapshot% "Case0.body"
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
theorem parsed : RegExpTextSeparator.parse (RegExpModifierParts.tokens pieces) = some program := by kernel_rfl

theorem step0 : RegExpTextSeparator.Cuts.Step program updates 0 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step1 : RegExpTextSeparator.Cuts.Step program updates 1 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step2 : RegExpTextSeparator.Cuts.Step program updates 2 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step3 : RegExpTextSeparator.Cuts.Step program updates 3 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step4 : RegExpTextSeparator.Cuts.Step program updates 4 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step5 : RegExpTextSeparator.Cuts.Step program updates 5 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step6 : RegExpTextSeparator.Cuts.Step program updates 6 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step7 : RegExpTextSeparator.Cuts.Step program updates 7 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step8 : RegExpTextSeparator.Cuts.Step program updates 8 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step9 : RegExpTextSeparator.Cuts.Step program updates 9 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step10 : RegExpTextSeparator.Cuts.Step program updates 10 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step11 : RegExpTextSeparator.Cuts.Step program updates 11 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step12 : RegExpTextSeparator.Cuts.Step program updates 12 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step13 : RegExpTextSeparator.Cuts.Step program updates 13 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step14 : RegExpTextSeparator.Cuts.Step program updates 14 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step15 : RegExpTextSeparator.Cuts.Step program updates 15 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step16 : RegExpTextSeparator.Cuts.Step program updates 16 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step17 : RegExpTextSeparator.Cuts.Step program updates 17 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step18 : RegExpTextSeparator.Cuts.Step program updates 18 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step19 : RegExpTextSeparator.Cuts.Step program updates 19 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step20 : RegExpTextSeparator.Cuts.Step program updates 20 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step21 : RegExpTextSeparator.Cuts.Step program updates 21 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step22 : RegExpTextSeparator.Cuts.Step program updates 22 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step23 : RegExpTextSeparator.Cuts.Step program updates 23 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step24 : RegExpTextSeparator.Cuts.Step program updates 24 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step25 : RegExpTextSeparator.Cuts.Step program updates 25 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step26 : RegExpTextSeparator.Cuts.Step program updates 26 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step27 : RegExpTextSeparator.Cuts.Step program updates 27 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step28 : RegExpTextSeparator.Cuts.Step program updates 28 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step29 : RegExpTextSeparator.Cuts.Step program updates 29 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step30 : RegExpTextSeparator.Cuts.Step program updates 30 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step31 : RegExpTextSeparator.Cuts.Step program updates 31 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step32 : RegExpTextSeparator.Cuts.Step program updates 32 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step33 : RegExpTextSeparator.Cuts.Step program updates 33 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step34 : RegExpTextSeparator.Cuts.Step program updates 34 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step35 : RegExpTextSeparator.Cuts.Step program updates 35 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step36 : RegExpTextSeparator.Cuts.Step program updates 36 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step37 : RegExpTextSeparator.Cuts.Step program updates 37 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step38 : RegExpTextSeparator.Cuts.Step program updates 38 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl
theorem step39 : RegExpTextSeparator.Cuts.Step program updates 39 := by
  unfold RegExpTextSeparator.Cuts.Step WorldReplay.Step
  kernel_rfl

theorem evaluated : RegExpTextSeparator.check program = true := by
  apply RegExpTextSeparator.Cuts.checked (ds := updates) (by kernel_rfl)
  refine RegExpTextSeparator.Cuts.resume step0 ?_
  refine RegExpTextSeparator.Cuts.resume step1 ?_
  refine RegExpTextSeparator.Cuts.resume step2 ?_
  refine RegExpTextSeparator.Cuts.resume step3 ?_
  refine RegExpTextSeparator.Cuts.resume step4 ?_
  refine RegExpTextSeparator.Cuts.resume step5 ?_
  refine RegExpTextSeparator.Cuts.resume step6 ?_
  refine RegExpTextSeparator.Cuts.resume step7 ?_
  refine RegExpTextSeparator.Cuts.resume step8 ?_
  refine RegExpTextSeparator.Cuts.resume step9 ?_
  refine RegExpTextSeparator.Cuts.resume step10 ?_
  refine RegExpTextSeparator.Cuts.resume step11 ?_
  refine RegExpTextSeparator.Cuts.resume step12 ?_
  refine RegExpTextSeparator.Cuts.resume step13 ?_
  refine RegExpTextSeparator.Cuts.resume step14 ?_
  refine RegExpTextSeparator.Cuts.resume step15 ?_
  refine RegExpTextSeparator.Cuts.resume step16 ?_
  refine RegExpTextSeparator.Cuts.resume step17 ?_
  refine RegExpTextSeparator.Cuts.resume step18 ?_
  refine RegExpTextSeparator.Cuts.resume step19 ?_
  refine RegExpTextSeparator.Cuts.resume step20 ?_
  refine RegExpTextSeparator.Cuts.resume step21 ?_
  refine RegExpTextSeparator.Cuts.resume step22 ?_
  refine RegExpTextSeparator.Cuts.resume step23 ?_
  refine RegExpTextSeparator.Cuts.resume step24 ?_
  refine RegExpTextSeparator.Cuts.resume step25 ?_
  refine RegExpTextSeparator.Cuts.resume step26 ?_
  refine RegExpTextSeparator.Cuts.resume step27 ?_
  refine RegExpTextSeparator.Cuts.resume step28 ?_
  refine RegExpTextSeparator.Cuts.resume step29 ?_
  refine RegExpTextSeparator.Cuts.resume step30 ?_
  refine RegExpTextSeparator.Cuts.resume step31 ?_
  refine RegExpTextSeparator.Cuts.resume step32 ?_
  refine RegExpTextSeparator.Cuts.resume step33 ?_
  refine RegExpTextSeparator.Cuts.resume step34 ?_
  refine RegExpTextSeparator.Cuts.resume step35 ?_
  refine RegExpTextSeparator.Cuts.resume step36 ?_
  refine RegExpTextSeparator.Cuts.resume step37 ?_
  refine RegExpTextSeparator.Cuts.resume step38 ?_
  refine RegExpTextSeparator.Cuts.resume step39 ?_
  unfold RegExpTextSeparator.Cuts.Pending WorldReplay.Pending
  kernel_rfl

theorem proved : ∀ strict, RegExpTextSeparator.Pass strict (script strict raw) :=
  fun strict => RegExpTextSeparator.pass_parts (strict := strict) bind comment spelling covered parsed evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
